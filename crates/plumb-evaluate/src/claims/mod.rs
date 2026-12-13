use crate::ledger::collect_claim_ledger;
use crate::num::{
    Elementary, Interval, Jet6, Q, QuadTolerance, UnitScale, Units, exact_sqrt, q_canonical, q_cmp,
    q_from_decimal, q_int, q_mod, q_one, q_pow_i32, q_rat, q_zero, quadrature, type_arg_scale,
    unit_scale, unit_symbol_scale,
};
use crate::structured::{self, Failure, Grid};
use crate::table::{LookupMatch, Table, TableError, integer_range, row_index};
use num_traits::{One, Signed, ToPrimitive, Zero};
use plumb_domain::{
    AssumptionKind, AssumptionLedger, ConflictKind, Disposition, EvidenceMethod, ExecutionState,
    Finding, Outcome, PremiseAdmissibility, RefusalReason, UnassessedReason, UnresolvedReason,
};
use plumb_syntax::ast::{
    Arg, BinOp, CmpOp, Def, Domain, Expr, ExprKind, Goal, InterpolationCall, Judge, Param, Path,
    Prop, Type, UnOp, Verb,
};
use plumb_syntax::ir::{
    ElaboratedProgram, LoadedArtifact, ResolvedBridge, ResolvedClaim, ResolvedProgram,
    ResolvedTable, ResolvedTheory, TypedTable,
};
use plumb_syntax::{parser::parse_expr, span::SourceFile};
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

#[doc(hidden)]
pub const EXACT: ConflictKind = ConflictKind::ExactWitness;
#[doc(hidden)]
pub const ENCLOSURE: ConflictKind = ConflictKind::CertifiedEnclosure;
#[doc(hidden)]
pub const ANALYTIC: EvidenceMethod = EvidenceMethod::ReviewedAnalytic;
#[doc(hidden)]
pub const MAX_LOWERING_NODES: usize = 750_000;
#[doc(hidden)]
pub const MAX_DEF_EXPANSIONS: usize = 4_096;
const MAX_LOWERING_DEPTH: u32 = 128;
const MAX_POLY_TERMS: usize = 2_048;
const MAX_POWER: u32 = 64;
const MAX_RATIONAL_BITS: u64 = 65_536;
#[doc(hidden)]
pub use plumb_domain::Measures;
#[doc(hidden)]
pub type Symbols = BTreeMap<String, Scalar>;

pub fn evaluate_claim(program: &ElaboratedProgram, claim: &ResolvedClaim) -> Finding {
    let mut assumptions = collect_claim_ledger(program, claim);
    let mut measures = BTreeMap::new();
    let checker = Checker {
        program: &program.resolved,
        certified: None,
        typed_tables: &program.typed_tables,
        artifacts: &program.artifacts,
        claim,
        assumptions: &assumptions,
    };
    let disposition = checker.run(&mut measures);
    let (execution, premise_admissibility) = match &disposition {
        Disposition::Evaluated {
            outcome: Outcome::ConditionalResult { detail, .. },
        } => (
            ExecutionState::Completed,
            PremiseAdmissibility::Witnessed {
                witness: detail.clone(),
            },
        ),
        Disposition::Evaluated {
            outcome: Outcome::Conflict { witness, .. },
        } => {
            super::ledger::record_conflict_bindings(&claim.name, &claim.judges, &mut assumptions);
            (
                ExecutionState::Completed,
                PremiseAdmissibility::Witnessed {
                    witness: witness.clone(),
                },
            )
        }
        Disposition::Evaluated { .. } => {
            (ExecutionState::Completed, PremiseAdmissibility::Unchecked)
        }
        _ => (ExecutionState::NotRun, PremiseAdmissibility::Unchecked),
    };
    Finding {
        obligation_id: claim.name.clone(),
        observed: Vec::new(),
        comparison_inputs: None,
        execution,
        premise_admissibility,
        disposition,
        assumptions,
        active_biases: Vec::new(),
        checker_id: Some(claim.method.name.text.clone()),
        bridge_id: None,
        measures,
        assumption_hitting_sets: None,
    }
}

fn evaluated(outcome: Outcome) -> Disposition {
    Disposition::Evaluated { outcome }
}

fn conditional(detail: &str) -> Disposition {
    evaluated(Outcome::ConditionalResult {
        method: ANALYTIC,
        detail: detail.into(),
    })
}

fn conflict(kind: ConflictKind, witness: String) -> Disposition {
    evaluated(Outcome::Conflict {
        kind,
        method: ANALYTIC,
        witness,
    })
}

fn unresolved(reason: UnresolvedReason, detail: &str) -> Disposition {
    evaluated(Outcome::Unresolved {
        reason,
        detail: detail.into(),
    })
}

fn blocked(reason: RefusalReason, detail: &str) -> Disposition {
    Disposition::Blocked {
        reason,
        blocked_by: None,
        detail: detail.into(),
    }
}

fn measure(measures: &mut Measures, name: &str, value: &Q) {
    measures.insert(name.into(), q_canonical(value).into());
}

fn enclosure(measures: &mut Measures, name: &str, value: &Interval) {
    let rounded = value.round_for_measure();
    measures.insert(
        name.into(),
        plumb_domain::IntervalBound::exact(&rounded.lo, &rounded.hi).into(),
    );
}

#[derive(Clone, Default)]
struct Scope<'a> {
    locals: Symbols,
    formal_readings: Option<&'a Symbols>,
    statistic: Option<derivative::Statistic<'a>>,
    certified: Option<&'a certified::Inputs<'a>>,
    captured_lets: CapturedLets,
    let_checks: BTreeMap<String, Rc<LetChecks<'a>>>,
    ranges: Rc<BTreeMap<String, Interval>>,
    rows: BTreeMap<String, BoundRow<'a>>,
    theories: BTreeMap<String, &'a ResolvedTheory>,
    theory: Option<&'a ResolvedTheory>,
    instance: Option<&'a ResolvedTheory>,
    intervals: Rc<BTreeMap<String, Interval>>,
    bridge: Option<&'a ResolvedBridge>,
    parameters: Option<Theory<'a>>,
}

impl<'a> Scope<'a> {
    fn global(&self) -> Self {
        Self {
            formal_readings: self.formal_readings,
            statistic: self.statistic,
            parameters: self.parameters.clone(),
            instance: self.instance,
            ranges: self.ranges.clone(),
            intervals: self.intervals.clone(),
            ..Self::default()
        }
    }

    fn owner(&self, program: &'a ResolvedProgram, path: &Path) -> Option<&'a ResolvedTheory> {
        match path.segments.as_slice() {
            [_] if !path.declaration => self.theory,
            [prefix, _] => (!path.declaration)
                .then(|| self.theories.get(&prefix.text).copied())
                .flatten()
                .or_else(|| program.theories.get(&prefix.text)),
            _ => None,
        }
    }
}

impl<'a> Scope<'a> {
    fn derivative_inputs(&self, body: &Expr) -> std::borrow::Cow<'_, Scope<'a>> {
        use std::borrow::Cow;

        if self.intervals.is_empty() {
            return Cow::Borrowed(self);
        }
        let coordinates = RefCell::new(BTreeSet::new());
        let nested_lets = RefCell::new(BTreeSet::new());
        body.any_subexpression(&|e| {
            match &e.kind {
                ExprKind::Deriv { var, .. } => {
                    coordinates.borrow_mut().insert(var.dotted());
                }
                ExprKind::Let { var, .. } => {
                    nested_lets.borrow_mut().insert(var.text.clone());
                }
                _ => {}
            }
            false
        });
        let coordinates = coordinates.into_inner();
        let nested_lets = nested_lets.into_inner();
        if coordinates.is_empty() {
            return Cow::Borrowed(self);
        }
        let mut scope = self.clone();
        let symbols = coordinates
            .iter()
            .map(|name| {
                if nested_lets.contains(name) {
                    return None;
                }
                match self.locals.get(name) {
                    Some(Scalar::Variable(symbol)) => Some(symbol),
                    _ => None,
                }
            })
            .collect::<Option<BTreeSet<_>>>();
        // A nested alias or a theory coordinate can resolve outside the current locals.
        if let Some(symbols) = symbols {
            Rc::make_mut(&mut scope.intervals).retain(|symbol, _| !symbols.contains(symbol));
        } else {
            scope.intervals = Rc::default();
        }
        Cow::Owned(scope)
    }

    fn unpruned_call_inputs(&self, body: &Expr) -> std::borrow::Cow<'_, Scope<'a>> {
        if self.intervals.is_empty() || !body.contains_derivative() {
            return std::borrow::Cow::Borrowed(self);
        }
        std::borrow::Cow::Owned(Self {
            intervals: Rc::default(),
            ..self.clone()
        })
    }
}

type CapturedLets = BTreeMap<String, Rc<(Rc<Expr>, CalculusLocals)>>;

#[derive(Default, Clone)]
pub(crate) struct CalculusLocals {
    pub names: BTreeMap<String, String>,
    pub lets: CapturedLets,
    pub inline_rows: BTreeMap<String, (String, usize)>,
}

impl CalculusLocals {
    fn scope<'p>(
        &self,
        program: &'p ResolvedProgram,
        ranges: Rc<BTreeMap<String, Interval>>,
    ) -> Option<Scope<'p>> {
        let mut scope = Scope {
            locals: self
                .names
                .iter()
                .map(|(name, symbol)| (name.clone(), Scalar::Variable(symbol.clone())))
                .collect(),
            captured_lets: self.lets.clone(),
            ranges,
            ..Scope::default()
        };
        for (var, (name, index)) in &self.inline_rows {
            scope.rows.insert(
                var.clone(),
                BoundRow::Inline {
                    table: program.tables.get(name)?,
                    index: *index,
                    depth: MAX_LOWERING_DEPTH,
                },
            );
        }
        Some(scope)
    }
}

struct LetChecks<'a> {
    value: &'a Expr,
    scope: Scope<'a>,
    effects: GuardEffects,
}

type ScaledColumns<'a> = BTreeMap<&'a str, (&'a [Q], UnitScale)>;

#[derive(Clone)]
enum BoundRow<'a> {
    Formal {
        level: u32,
        table: Option<&'a TypedTable>,
    },
    Inline {
        table: &'a ResolvedTable,
        index: usize,
        depth: u32,
    },
    Artifact {
        columns: Rc<ScaledColumns<'a>>,
        index: usize,
    },
}

impl<'a> BoundRow<'a> {
    fn cell(&self, name: &str, expand: &Expand<'a>, caller: &Scope<'a>) -> Option<Scalar> {
        match self {
            Self::Formal { level, table } => {
                derivative::formal_cell(&expand.program.units, *table, name, |key| {
                    Scalar::Variable(format!("@row:{level}:{key}"))
                })
            }
            Self::Inline {
                table,
                index,
                depth,
            } => {
                let col = table
                    .columns
                    .iter()
                    .position(|column| column.text == name)?;
                let cell = table.rows.get(*index)?.cells.get(col)?;
                if expand.candidate_only
                    && !expand.program.candidate_files.contains(&table.span.file)
                {
                    return Some(Scalar::Variable(format!(
                        "@lib:{}[{index}].{name}",
                        table.name
                    )));
                }
                let scope = Scope { ..caller.global() };
                expand.expr(cell, &scope, *depth)
            }
            Self::Artifact { columns, index } => {
                let (values, scale) = columns.get(name)?;
                Some(Scalar::quantity(values.get(*index)?.clone(), scale.clone()))
            }
        }
    }
}

#[derive(Clone)]
#[doc(hidden)]
pub struct Theory<'a> {
    decl: &'a ResolvedTheory,
    params: Rc<Symbols>,
}

#[doc(hidden)]
pub struct Expand<'a> {
    pub typed_tables: Option<&'a BTreeMap<String, TypedTable>>,
    pub artifacts: Option<&'a BTreeMap<String, LoadedArtifact>>,
    pub share_lets: bool,
    pub candidate_only: bool,
    pub exact_pi: bool,
    pub check_arguments: Cell<bool>,
    pub program: &'a ResolvedProgram,
    pub bindings: Symbols,
    pub parameter_bindings: Option<Theory<'a>>,
    pub nodes: Cell<usize>,
    pub definitions: Cell<usize>,
    pub exhausted: Cell<Option<LoweringLimit>>,
    pub guards: GuardChecks,
    pub track_ranges: bool,
}

/// A fixed lowering limit that stopped a claim from being expanded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[doc(hidden)]
pub enum LoweringLimit {
    Steps,
    Definitions,
    Depth(u32),
    DerivativeDepth(u32),
}

impl LoweringLimit {
    fn detail(self) -> String {
        match self {
            Self::Steps => steps_exhausted(),
            Self::Definitions => format!(
                "the claim expands more than {MAX_DEF_EXPANSIONS} definition calls; simplify the definitions or bind repeated calls with `let`"
            ),
            Self::Depth(limit) => format!(
                "the claim nests expressions deeper than {limit} levels; group long chains of terms or bind intermediate results with `let`"
            ),
            Self::DerivativeDepth(limit) => format!(
                "symbolic differentiation exceeded its nesting limit of {limit} levels; group long chains of terms or simplify the differentiated expression"
            ),
        }
    }
}

fn steps_exhausted() -> String {
    format!(
        "the claim's evaluation budget of {MAX_LOWERING_NODES} expression steps ran out; simplify the expression or bind repeated subexpressions with `let`"
    )
}

#[derive(Default)]
#[doc(hidden)]
pub struct GuardChecks {
    effects: RefCell<GuardEffects>,
    coordinates: RefCell<Vec<String>>,
    identity_only: bool,
}

#[derive(Clone, Default)]
struct GuardEffects {
    failure: Option<(Rc<str>, bool)>,
    read: Option<Rc<str>>,
    differentiated: Option<Rc<str>>,
}

impl GuardEffects {
    fn include(&mut self, effects: Self) {
        if matches!(self.failure, Some((_, false))) && matches!(effects.failure, Some((_, true))) {
            self.failure = effects.failure;
        } else {
            self.failure = self.failure.take().or(effects.failure);
        }
        self.read = self.read.take().or(effects.read);
        self.differentiated = self.differentiated.take().or(effects.differentiated);
    }
}

impl GuardChecks {
    fn depends_on_coordinate(&self, value: &Scalar) -> bool {
        let coordinates = self.coordinates.borrow();
        let mut depends = false;
        if !coordinates.is_empty() {
            value.visit(&mut |node| {
                if let Scalar::Variable(name) = node {
                    depends |= coordinates.contains(name);
                }
            });
        }
        depends
    }

    fn with_coordinates<T>(
        &self,
        symbols: impl IntoIterator<Item = String>,
        lower: impl FnOnce() -> T,
    ) -> T {
        let count = self.coordinates.borrow().len();
        self.coordinates.borrow_mut().extend(symbols);
        let value = lower();
        self.coordinates.borrow_mut().truncate(count);
        value
    }

    fn possibly_reached<T>(&self, lower: impl FnOnce() -> T) -> T {
        let previous = self.effects.take();
        let value = lower();
        let mut effects = self.effects.replace(previous);
        if let Some((_, violated)) = &mut effects.failure {
            *violated = false;
        }
        self.include(effects);
        value
    }

    fn certified<T>(&self, lower: impl FnOnce() -> T) -> Option<T> {
        let previous = self.effects.take();
        let value = lower();
        let effects = self.effects.replace(previous);
        let certified = effects.failure.is_none() && effects.differentiated.is_none();
        self.include(effects);
        certified.then_some(value)
    }

    fn include(&self, effects: GuardEffects) {
        self.effects.borrow_mut().include(effects);
    }

    fn failure(&self) -> Option<(bool, String)> {
        let effects = self.effects.borrow();
        if let Some((name, violated)) = &effects.failure {
            let status = if *violated {
                "failed"
            } else {
                "could not be certified"
            };
            Some((*violated, format!("domain guard {status} for `{name}`")))
        } else {
            // The claim's closed box does not certify a neighborhood for derivatives.
            effects.differentiated.as_ref().map(|name| {
                (
                    false,
                    format!(
                        "domain guard could not be certified for `{name}` under differentiation"
                    ),
                )
            })
        }
    }

    fn disposition(&self) -> Option<Disposition> {
        let (violated, detail) = self.failure()?;
        Some(if violated {
            blocked(RefusalReason::DomainViolation, &detail)
        } else {
            unresolved(UnresolvedReason::BoundTooLoose, &detail)
        })
    }
}

enum Arguments<'a> {
    Reference,
    Call(&'a [Arg]),
}

impl<'a> Expand<'a> {
    fn spend_nodes(&self, count: usize) -> Option<()> {
        let Some(left) = self.nodes.get().checked_sub(count) else {
            return self.exhaust(LoweringLimit::Steps);
        };
        self.nodes.set(left);
        Some(())
    }

    fn limit(&self) -> Option<Disposition> {
        let limit = self.exhausted.get()?;
        Some(unresolved(UnresolvedReason::WorkLimit, &limit.detail()))
    }

    fn spend_definition(&self) -> Option<()> {
        let Some(left) = self.definitions.get().checked_sub(1) else {
            return self.exhaust(LoweringLimit::Definitions);
        };
        self.definitions.set(left);
        Some(())
    }

    fn deeper(&self, depth: u32) -> Option<u32> {
        depth
            .checked_sub(1)
            .or_else(|| self.exhaust(LoweringLimit::Depth(MAX_LOWERING_DEPTH)))
    }

    fn exhaust<T>(&self, limit: LoweringLimit) -> Option<T> {
        if self.exhausted.get().is_none() {
            self.exhausted.set(Some(limit));
        }
        None
    }

    fn clone_scalar(&self, value: &Scalar) -> Option<Scalar> {
        self.check_size(value, 192)?;
        Some(value.clone())
    }

    fn check_size(&self, value: &Scalar, depth: u32) -> Option<()> {
        self.check_size_limit(value, depth, LoweringLimit::Depth(depth))
    }

    fn check_size_limit(&self, value: &Scalar, depth: u32, limit: LoweringLimit) -> Option<()> {
        let Some(depth) = depth.checked_sub(1) else {
            return self.exhaust(limit);
        };
        self.spend_nodes(1)?;
        match value {
            Scalar::Sum(a, b)
            | Scalar::Difference(a, b)
            | Scalar::Product(a, b)
            | Scalar::Quotient(a, b)
            | Scalar::Power(a, b) => {
                self.check_size_limit(a, depth, limit)?;
                self.check_size_limit(b, depth, limit)?;
            }
            Scalar::Integral { lo, hi, body, .. } => {
                self.check_size_limit(lo, depth, limit)?;
                self.check_size_limit(hi, depth, limit)?;
                self.check_size_limit(body, depth, limit)?;
            }
            Scalar::Call(_, args) => {
                for arg in args {
                    self.check_size_limit(arg, depth, limit)?;
                }
            }
            _ => {}
        }
        Some(())
    }

    fn expr<'e>(&self, expr: &'e Expr, scope: &Scope<'e>, depth: u32) -> Option<Scalar> {
        self.spend_nodes(1)?;
        let depth = self.deeper(depth)?;
        match &expr.kind {
            ExprKind::Chain { .. }
            | ExprKind::Unary { op: UnOp::Not, .. }
            | ExprKind::Binary {
                op: BinOp::And | BinOp::Or,
                ..
            } => self.predicate(expr, scope, depth),
            ExprKind::Unary {
                op: UnOp::Neg,
                operand,
            } => Some(Scalar::binary(
                BinOp::Mul,
                Scalar::int(-1),
                self.expr(operand, scope, depth)?,
            )),
            ExprKind::Binary { op, lhs, rhs } => Some(Scalar::binary(
                *op,
                self.expr(lhs, scope, depth)?,
                self.expr(rhs, scope, depth)?,
            )),
            ExprKind::If { guard, yes, no } => self.lower_choice(guard, yes, no, scope, depth),
            ExprKind::Let { var, value, body } => self.lower_let(var, value, body, scope, depth),
            _ => self.lower_term(expr, scope, depth),
        }
    }

    #[cfg_attr(debug_assertions, inline(never))]
    fn lower_term<'e>(&self, expr: &'e Expr, scope: &Scope<'e>, depth: u32) -> Option<Scalar> {
        Some(match &expr.kind {
            ExprKind::Number(value) => Scalar::Number(q_from_decimal(value)?),
            ExprKind::Quantity { value, unit } => Scalar::quantity(
                q_from_decimal(value)?,
                unit_scale(&self.program.units, unit)?,
            ),
            ExprKind::Name(path) => self.reference(path, Arguments::Reference, scope, depth)?,
            ExprKind::Call { callee, args } => {
                self.reference(callee, Arguments::Call(args), scope, depth)?
            }
            ExprKind::Array(items) => Scalar::array(
                items
                    .iter()
                    .map(|e| self.expr(e, scope, depth).unwrap_or(Scalar::Unsupported))
                    .collect(),
            ),
            ExprKind::Subscript { base, index } => {
                let base = self.expr(base, scope, depth)?;
                let index = self.expr(index, scope, depth)?;
                self.check_size(&base, 128)?;
                Scalar::subscript(base, index)?
            }
            ExprKind::Index { base, column } => match &base.kind {
                ExprKind::Name(path) => {
                    let name = path.dotted();
                    if let Some(row) = scope.rows.get(&name) {
                        let cell = row.cell(&column.value, self, scope)?;
                        self.check_size(&cell, 192)?;
                        cell
                    } else {
                        self.clone_scalar(scope.locals.get(&format!("{name}[{}]", column.value))?)?
                    }
                }
                ExprKind::RowIndex { table, index } => {
                    self.indexed_cell(table, index, &column.value, scope, depth)?
                }
                _ => return None,
            },
            ExprKind::Lookup {
                var,
                table,
                predicate,
                body,
            } => self.lookup(var, table, predicate, body, scope, depth)?,
            ExprKind::Deriv { var, body } => self.lower_derivative(var, body, scope, depth)?,
            ExprKind::Fold {
                op,
                var,
                over,
                body,
            } => self.lower_fold(op, var, over, body, scope, depth)?,
            _ => return None,
        })
    }

    #[cfg_attr(debug_assertions, inline(never))]
    fn lower_derivative<'e>(
        &self,
        var: &'e Path,
        body: &'e Expr,
        scope: &Scope<'e>,
        depth: u32,
    ) -> Option<Scalar> {
        let coordinate = self.reference(var, Arguments::Reference, scope, depth)?;
        let Scalar::Variable(symbol) = coordinate else {
            return None;
        };
        let mut symbolic = scope.clone();
        Rc::make_mut(&mut symbolic.intervals).remove(&symbol);
        let value = self.guards.with_coordinates([symbol.clone()], || {
            self.guards.certified(|| self.expr(body, &symbolic, depth))
        });
        self.derivative(&value??, &symbol)
    }

    #[cfg_attr(debug_assertions, inline(never))]
    fn lower_choice<'e>(
        &self,
        guard: &'e Expr,
        yes: &'e Expr,
        no: &'e Expr,
        scope: &Scope<'e>,
        depth: u32,
    ) -> Option<Scalar> {
        let guard = self
            .guards
            .certified(|| self.predicate(guard, scope, depth))??;
        if !self.guards.depends_on_coordinate(&guard)
            && let Some(truth) = guard.closed_truth(&scope.intervals)
        {
            return self.expr(if truth { yes } else { no }, scope, depth);
        }
        let truth = self
            .track_ranges
            .then(|| guard.truth_in(&scope.ranges))
            .flatten();
        let mut effects = self.guards.effects.take();
        let arm = |expr, yes| {
            let mut inner = scope.clone();
            if self.track_ranges
                && truth.is_none()
                && let Some((name, panel)) =
                    guard.restrict_branch(&|name| scope.ranges.get(name).cloned(), yes)
            {
                Rc::make_mut(&mut inner.ranges).insert(name.to_owned(), panel);
            }
            self.expr(expr, &inner, depth)
                .unwrap_or(Scalar::Unsupported)
        };
        let yes = arm(yes, true);
        let mut yes_effects = self.guards.effects.take();
        let no = arm(no, false);
        let no_effects = self.guards.effects.take();
        match truth {
            Some(selected) => {
                let (active, inactive) = if selected {
                    (yes_effects, no_effects)
                } else {
                    (no_effects, yes_effects)
                };
                effects.include(active);
                // A pointwise choice may switch arms in the derivative's neighborhood.
                if self.guards.depends_on_coordinate(&guard) {
                    effects.differentiated = effects.differentiated.or(inactive
                        .differentiated
                        .or_else(|| inactive.failure.map(|(name, _)| name)));
                }
                // A later derivative may read this choice through a captured let.
                effects.read = effects.read.or(inactive.read);
            }
            None => {
                yes_effects.include(no_effects);
                if let Some((_, violated)) = &mut yes_effects.failure {
                    *violated = false;
                }
                effects.include(yes_effects);
            }
        }
        self.guards.effects.replace(effects);
        Some(Scalar::call(Function::Choice, vec![guard, yes, no]))
    }

    #[cfg_attr(debug_assertions, inline(never))]
    fn lower_let<'e>(
        &self,
        var: &plumb_syntax::ast::Ident,
        value: &'e Expr,
        body: &'e Expr,
        scope: &Scope<'e>,
        depth: u32,
    ) -> Option<Scalar> {
        if !body.reads(&var.text) {
            return self.expr(body, scope, depth);
        }
        let mut inner = scope.clone();
        inner.rows.remove(&var.text);
        let rhs_scope = scope.derivative_inputs(body);
        inner.captured_lets.remove(&var.text);
        let previous = self.guards.effects.take();
        let rhs = self
            .expr(value, &rhs_scope, depth)
            .unwrap_or(Scalar::Unsupported);
        let effects = self.guards.effects.replace(previous);
        if effects.read.is_some() {
            inner.let_checks.insert(
                var.text.clone(),
                Rc::new(LetChecks {
                    value,
                    scope: scope.clone(),
                    effects,
                }),
            );
        } else {
            inner.let_checks.remove(&var.text);
        }
        if self.share_lets
            && !body.contains_derivative()
            && rhs.items().is_none()
            && !matches!(rhs, Scalar::Number(_) | Scalar::Variable(_))
        {
            let symbol = format!("@let:{}:{}", var.span.start, self.nodes.get());
            if self.track_ranges
                && let Some(range) = rhs.interval(&scope.ranges)
            {
                Rc::make_mut(&mut inner.ranges).insert(symbol.clone(), range);
            }
            inner
                .locals
                .insert(var.text.clone(), Scalar::Variable(symbol.clone()));
            let dependent = self
                .guards
                .depends_on_coordinate(&rhs)
                .then(|| symbol.clone());
            let body = self
                .guards
                .with_coordinates(dependent, || self.expr(body, &inner, depth))?;
            Some(Scalar::Call(Function::Let(symbol), vec![rhs, body]))
        } else {
            inner.locals.insert(var.text.clone(), rhs);
            self.expr(body, &inner, depth)
        }
    }

    #[cfg_attr(debug_assertions, inline(never))]
    fn lower_fold<'e>(
        &self,
        op: &Path,
        var: &plumb_syntax::ast::Ident,
        over: &'e Expr,
        body: &'e Expr,
        scope: &Scope<'e>,
        depth: u32,
    ) -> Option<Scalar> {
        let op = op.dotted();
        if matches!(op.as_str(), "sum" | "prod") && over.positional_range().is_some() {
            return self.integer_fold(op == "prod", var, over, body, scope, depth);
        }
        if matches!(op.as_str(), "sum" | "prod")
            && let Some(statistic) = scope.statistic
        {
            let (source, len, inner) = statistic.with_row(over, &var.text, scope)?;
            let body = self.expr(body, &inner, depth)?;
            return Some(Scalar::call(
                Function::Opaque(format!("@{op}:{source}")),
                vec![Scalar::int(len as i128), body],
            ));
        }
        Some(if matches!(op.as_str(), "integral" | "certified_root") {
            let ExprKind::Call { callee, args } = &over.kind else {
                return None;
            };
            let [lo, hi] = args.as_slice() else {
                return None;
            };
            if callee.builtin_ref() != Some("range") {
                return None;
            }
            let lo = self.expr(&lo.value, scope, depth)?;
            let hi = self.expr(&hi.value, scope, depth)?;
            let variable = format!("@{}:{}", var.span.file.0, var.span.start);
            let mut inner = scope.clone();
            if self.track_ranges
                && let (Some(lo), Some(hi)) =
                    (lo.interval(&scope.ranges), hi.interval(&scope.ranges))
            {
                Rc::make_mut(&mut inner.ranges).insert(variable.clone(), lo.hull(&hi));
            }
            inner
                .locals
                .insert(var.text.clone(), Scalar::Variable(variable.clone()));
            inner.captured_lets.remove(&var.text);
            inner.let_checks.remove(&var.text);
            let body = self.expr(body, &inner, depth)?;
            if op == "certified_root" {
                return Some(Scalar::Call(Function::Root(variable), vec![lo, hi, body]));
            }
            Scalar::Integral {
                variable,
                lo: Rc::new(lo),
                hi: Rc::new(hi),
                body: Rc::new(body),
            }
        } else {
            let table = Table::get(over, self.program, self.typed_tables)?;
            let (bin_op, identity) = match op.as_str() {
                "sum" => (BinOp::Add, 0),
                "prod" => (BinOp::Mul, 1),
                _ => return None,
            };
            let mut inner = scope.clone();
            let mut values = Vec::new();
            self.visit_rows(table, depth, |row| {
                inner.rows.insert(var.text.clone(), row);
                let value = self.expr(body, &inner, depth)?;
                values.push(value);
                Some(())
            })?;
            Scalar::balanced(bin_op, values).unwrap_or_else(|| Scalar::int(identity))
        })
    }

    fn indexed_cell(
        &self,
        source: &Expr,
        index: &Expr,
        column: &str,
        scope: &Scope<'a>,
        depth: u32,
    ) -> Option<Scalar> {
        if let Some(statistic) = scope.statistic {
            return statistic.indexed_cell(source, self.expr(index, scope, depth)?, column);
        }
        let table = Table::get(source, self.program, self.typed_tables)?;
        let name = Table::name(source);
        let index = self.expr(index, scope, depth)?;
        let cell = |row: usize| {
            self.spend_nodes(1)?;
            match &table {
                Table::Inline(table) => BoundRow::Inline {
                    table,
                    index: row,
                    depth,
                }
                .cell(column, self, scope),
                Table::Artifact(table) => {
                    let (unit, values) = table.columns.get(column)?;
                    Some(Scalar::quantity(
                        values.get(row)?.clone(),
                        type_arg_scale(&self.program.units, unit)?,
                    ))
                }
            }
        };
        let known_index = index.exact().or_else(|| {
            let interval = index.interval(&scope.intervals)?;
            interval.is_point().then_some(interval.lo)
        });
        if let Some(i) = known_index {
            return match row_index(&name, Some(&i), table.len()) {
                Ok(row) => cell(row),
                Err(error) => Some(Scalar::table_error(error)),
            };
        }
        let mut args = vec![index];
        for row in 0..table.len() {
            args.push(
                self.guards
                    .possibly_reached(|| cell(row))
                    .unwrap_or(Scalar::Unsupported),
            );
        }
        Some(Scalar::Call(Function::RowIndex(name), args))
    }

    fn lookup(
        &self,
        var: &plumb_syntax::ast::Ident,
        source: &Expr,
        predicate: &Expr,
        body: &Expr,
        scope: &Scope<'a>,
        depth: u32,
    ) -> Option<Scalar> {
        if let Some(statistic) = scope.statistic {
            let (source, _, inner) = statistic.with_row(source, &var.text, scope)?;
            // Different queries can happen to select the same physical cell.
            return Some(Scalar::call(
                Function::Opaque(format!("@lookup:{source}")),
                vec![
                    self.predicate(predicate, &inner, depth)?,
                    self.expr(body, &inner, depth)?,
                ],
            ));
        }
        let table = Table::get(source, self.program, self.typed_tables)?;
        let name = Table::name(source);
        let mut candidates = Vec::new();
        self.visit_rows(table, depth, |row| {
            let mut inner = scope.clone();
            inner.rows.insert(var.text.clone(), row.clone());
            let guard = self
                .predicate(predicate, &inner, depth)
                .unwrap_or(Scalar::Unsupported);
            let truth = guard.closed_truth(&inner.intervals);
            candidates.push((row, guard, truth));
            Some(())
        })?;
        let mut matched = LookupMatch::default();
        for (index, (_, _, truth)) in candidates.iter().enumerate() {
            matched.record(index, *truth);
        }
        let mut inner = scope.clone();
        match matched.finish(&name) {
            Ok(index) => {
                let (row, _, _) = candidates.swap_remove(index);
                inner.rows.insert(var.text.clone(), row);
                self.expr(body, &inner, depth)
            }
            Err(error @ TableError::Domain(_)) => Some(Scalar::table_error(error)),
            Err(TableError::Indeterminate(_) | TableError::WorkLimit(_)) => {
                let mut args = Vec::new();
                for (row, guard, truth) in candidates {
                    if truth != Some(false) {
                        inner.rows.insert(var.text.clone(), row);
                        args.push(guard);
                        args.push(
                            self.guards
                                .possibly_reached(|| self.expr(body, &inner, depth))
                                .unwrap_or(Scalar::Unsupported),
                        );
                    }
                }
                Some(Scalar::Call(Function::Lookup(name), args))
            }
        }
    }

    fn integer_fold(
        &self,
        product: bool,
        var: &plumb_syntax::ast::Ident,
        over: &Expr,
        body: &Expr,
        scope: &Scope<'a>,
        depth: u32,
    ) -> Option<Scalar> {
        let (lo, hi) = over.positional_range()?;
        let bound = |expr: &Expr| {
            self.expr(expr, scope, depth).or_else(|| {
                let direct = match &expr.kind {
                    ExprKind::Unary {
                        op: UnOp::Neg,
                        operand,
                    } => &**operand,
                    _ => expr,
                };
                matches!(&direct.kind, ExprKind::Name(path) if path.builtin_ref() == Some("inf"))
                    .then(|| {
                        Scalar::table_error(TableError::Domain(
                            "range bounds must be finite".into(),
                        ))
                    })
            })
        };
        let (lo, hi) = (bound(lo)?, bound(hi)?);
        let mut inner = scope.clone();
        inner.rows.remove(&var.text);
        inner.captured_lets.remove(&var.text);
        inner.let_checks.remove(&var.text);
        match integer_range(lo.exact().as_ref(), hi.exact().as_ref()) {
            Ok((lo, count)) => {
                self.spend_nodes(count)?;
                let mut values = Vec::with_capacity(count);
                for offset in 0..count {
                    inner.locals.insert(
                        var.text.clone(),
                        Scalar::Number(&lo + q_int(offset as i128)),
                    );
                    values.push(self.expr(body, &inner, depth)?);
                }
                let op = if product { BinOp::Mul } else { BinOp::Add };
                Some(
                    Scalar::balanced(op, values)
                        .unwrap_or_else(|| Scalar::int(i128::from(product))),
                )
            }
            Err(error @ TableError::Domain(_)) => Some(Scalar::table_error(error)),
            Err(TableError::Indeterminate(_) | TableError::WorkLimit(_)) => {
                let symbol = format!(
                    "@range:{}:{}:{}",
                    var.span.file.0,
                    var.span.start,
                    self.nodes.get()
                );
                inner
                    .locals
                    .insert(var.text.clone(), Scalar::Variable(symbol.clone()));
                Some(Scalar::Call(
                    Function::IntegerFold(symbol, product),
                    vec![
                        lo,
                        hi,
                        self.guards
                            .possibly_reached(|| self.expr(body, &inner, depth))
                            .unwrap_or(Scalar::Unsupported),
                    ],
                ))
            }
        }
    }

    fn predicate<'e>(&self, expr: &'e Expr, scope: &Scope<'e>, depth: u32) -> Option<Scalar> {
        let depth = self.deeper(depth)?;
        self.spend_nodes(1)?;
        match &expr.kind {
            ExprKind::Chain { first, links } => {
                let mut lhs = self.expr(first, scope, depth)?;
                let mut terms = Vec::new();
                for (op, rhs) in links {
                    let right = self.expr(rhs, scope, depth)?;
                    terms.push(Scalar::call(
                        Function::Compare(*op),
                        vec![lhs, self.clone_scalar(&right)?],
                    ));
                    lhs = right;
                }
                Scalar::balanced_by(terms, |a, b| Scalar::call(Function::And, vec![a, b]))
            }
            ExprKind::Unary {
                op: UnOp::Not,
                operand,
            } => Some(Scalar::call(
                Function::Not,
                vec![self.predicate(operand, scope, depth)?],
            )),
            ExprKind::Binary {
                op: op @ (BinOp::And | BinOp::Or),
                lhs,
                rhs,
            } => Some(Scalar::call(
                if *op == BinOp::And {
                    Function::And
                } else {
                    Function::Or
                },
                vec![
                    self.predicate(lhs, scope, depth)?,
                    self.predicate(rhs, scope, depth)?,
                ],
            )),
            ExprKind::Name(path) if self.global_predicate(path, scope) => {
                self.reference(path, Arguments::Reference, scope, depth)
            }
            ExprKind::Call { callee, args } if self.global_predicate(callee, scope) => {
                self.reference(callee, Arguments::Call(args), scope, depth)
            }
            _ => None,
        }
    }

    fn global_predicate(&self, path: &Path, scope: &Scope<'_>) -> bool {
        if scope.owner(self.program, path).is_some() {
            return false;
        }
        if let [name] = path.segments.as_slice() {
            if scope
                .certified
                .is_some_and(|inputs| inputs.functions.contains_key(&name.text))
                || scope
                    .formal_readings
                    .is_some_and(|readings| readings.contains_key(&name.text))
            {
                return false;
            }
            if !path.declaration
                && (scope.locals.contains_key(&name.text)
                    || scope.captured_lets.contains_key(&name.text)
                    || scope.rows.contains_key(&name.text)
                    || scope.theories.contains_key(&name.text))
            {
                return false;
            }
        }
        self.named_predicate(
            path,
            &mut BTreeSet::new(),
            &mut BTreeMap::new(),
            MAX_LOWERING_DEPTH,
        )
    }

    fn named_predicate(
        &self,
        path: &Path,
        seen: &mut BTreeSet<String>,
        memo: &mut BTreeMap<String, bool>,
        depth: u32,
    ) -> bool {
        let Some(depth) = self.deeper(depth) else {
            return false;
        };
        if self.spend_nodes(1).is_none() {
            return false;
        }
        let name = path.dotted();
        if let Some(result) = memo.get(&name) {
            return *result;
        }
        let Some(def) = self.program.defs.get(&name) else {
            return false;
        };
        if !seen.insert(name.clone()) {
            return false;
        }
        let bound = def
            .def
            .params
            .iter()
            .map(|param| param.name.text.clone())
            .collect();
        let result = self.predicate_shape(&def.def.body, seen, memo, &bound, depth);
        seen.remove(&name);
        memo.insert(name, result);
        result
    }

    fn predicate_shape(
        &self,
        expr: &Expr,
        seen: &mut BTreeSet<String>,
        memo: &mut BTreeMap<String, bool>,
        bound: &BTreeSet<String>,
        depth: u32,
    ) -> bool {
        let Some(depth) = self.deeper(depth) else {
            return false;
        };
        if self.spend_nodes(1).is_none() {
            return false;
        }
        match &expr.kind {
            ExprKind::Chain { .. } => true,
            ExprKind::Unary {
                op: UnOp::Not,
                operand,
            } => self.predicate_shape(operand, seen, memo, bound, depth),
            ExprKind::Binary {
                op: BinOp::And | BinOp::Or,
                lhs,
                rhs,
            } => {
                self.predicate_shape(lhs, seen, memo, bound, depth)
                    && self.predicate_shape(rhs, seen, memo, bound, depth)
            }
            ExprKind::Name(path) if !path_shadowed(path, bound) => {
                self.named_predicate(path, seen, memo, depth)
            }
            ExprKind::Call { callee, .. } if !path_shadowed(callee, bound) => {
                self.named_predicate(callee, seen, memo, depth)
            }
            _ => false,
        }
    }

    fn framed_call(&self, body: &Expr, scope: &Scope<'a>, depth: u32) -> Option<Scalar> {
        let value = self.framed(body, scope, depth)?;
        let mut checks = Vec::new();
        for argument in scope.locals.values() {
            if argument.items().is_some() {
                argument.collect_call_checks(&mut checks);
            } else if argument.has_table_operation()
                || (argument.number().is_none()
                    && (self.check_arguments.get()
                        || !matches!(argument, Scalar::Variable(name) if !name.starts_with("@let:"))))
            {
                checks.push(argument);
            }
        }
        checks.retain(|arg| {
            self.check_arguments.get() || arg.has_table_operation() || !value.always_evaluates(arg)
        });
        self.require_arguments(value, &checks)
    }

    fn framed<'e>(&self, body: &'e Expr, scope: &Scope<'e>, depth: u32) -> Option<Scalar> {
        self.in_formal_frame(body, scope, |frame| self.expr(body, frame, depth))
    }

    fn in_formal_frame<'e>(
        &self,
        expr: &Expr,
        scope: &Scope<'e>,
        lower: impl FnOnce(&Scope<'e>) -> Option<Scalar>,
    ) -> Option<Scalar> {
        if !expr.contains_derivative() {
            return lower(scope);
        }
        let mut frame = scope.clone();
        let mut actuals = Symbols::new();
        let ranges = Rc::make_mut(&mut frame.ranges);
        let mut fresh = |name: &str, v: &Scalar| {
            let id = format!("@formal:{}:{}:{name}", self.nodes.get(), actuals.len());
            if let Scalar::Variable(symbol) = v
                && let Some(interval) = scope.intervals.get(symbol)
            {
                Rc::make_mut(&mut frame.intervals).insert(id.clone(), interval.clone());
            }
            if self.track_ranges
                && let Some(range) = v.interval(ranges)
            {
                ranges.insert(id.clone(), range);
            }
            actuals.insert(id.clone(), v.clone());
            Scalar::Variable(id)
        };
        for (name, value) in &mut frame.locals {
            *value = fresh(name, value);
        }
        if let Some(t) = &mut frame.parameters {
            for (name, value) in Rc::make_mut(&mut t.params) {
                *value = fresh(name, value);
            }
        }
        let dependent: Vec<_> = actuals
            .iter()
            .filter(|(_, value)| self.guards.depends_on_coordinate(value))
            .map(|(name, _)| name.clone())
            .collect();
        let value = self.guards.with_coordinates(dependent, || lower(&frame))?;
        self.substitute(&value, &actuals)
    }

    fn definition(
        &self,
        name: &str,
        def: &'a Def,
        scope: &Scope<'_>,
        depth: u32,
    ) -> Option<Scalar> {
        self.definition_guard(def, scope, depth)?;
        if def.params.is_empty()
            && let Some(statistic) = scope.statistic
            && let Some(symbol) = statistic.bind(scope.theory.map(|t| t.name.as_str()), name, def)
        {
            return Some(symbol);
        }
        self.framed_call(&def.body, scope, depth)
    }

    fn definition_guard(&self, def: &'a Def, scope: &Scope<'_>, depth: u32) -> Option<()> {
        // A reading identity is conditional on the original calls being defined.
        if let Some(guard) = &def.guard
            && !self.guards.identity_only
        {
            let name: Rc<str> = Rc::from(def.name.text.as_str());
            self.guards.effects.borrow_mut().read = Some(Rc::clone(&name));
            let predicate = self.guards.certified(|| {
                self.in_formal_frame(guard, scope, |frame| self.predicate(guard, frame, depth))
            })?;
            let truth = predicate.as_ref().and_then(|predicate| {
                self.check_size(predicate, 192)?;
                predicate.truth_in(&scope.ranges)
            });
            if truth != Some(true) {
                self.guards
                    .effects
                    .borrow_mut()
                    .failure
                    .get_or_insert((name, truth == Some(false)));
                return None;
            }
            if predicate.is_some_and(|predicate| self.guards.depends_on_coordinate(&predicate)) {
                self.guards.effects.borrow_mut().differentiated = Some(name);
            }
        }
        Some(())
    }

    fn substitute(&self, value: &Scalar, actuals: &Symbols) -> Option<Scalar> {
        // Charge every replacement before allocating the expanded tree.
        let mut fits = Some(());
        value.visit(&mut |node| {
            if fits.is_some() {
                fits = self.spend_nodes(1);
                if let Scalar::Variable(n) = node
                    && let Some(v) = actuals.get(n)
                {
                    fits = self.check_size(v, 128);
                }
            }
        });
        fits?;
        Some(rewrite(value, &|node| {
            if let Scalar::Variable(n) = node {
                actuals.get(n).cloned()
            } else {
                None
            }
        }))
    }

    fn visit_rows(
        &self,
        table: Table<'a>,
        depth: u32,
        mut visit: impl FnMut(BoundRow<'a>) -> Option<()>,
    ) -> Option<()> {
        // Charge rows before expansion, including repeated traversals in nested folds.
        self.spend_nodes(table.len())?;
        let table = match table {
            Table::Inline(table) => {
                for index in 0..table.rows.len() {
                    visit(BoundRow::Inline {
                        table,
                        index,
                        depth,
                    })?;
                }
                return Some(());
            }
            Table::Artifact(table) => table,
        };
        let mut columns = ScaledColumns::new();
        for (name, (unit, values)) in &table.columns {
            self.spend_nodes(1)?;
            let scale = type_arg_scale(&self.program.units, unit)?;
            columns.insert(name, (values, scale));
        }
        let columns = Rc::new(columns);
        for index in 0..table.nrows {
            visit(BoundRow::Artifact {
                columns: Rc::clone(&columns),
                index,
            })?;
        }
        Some(())
    }

    fn scalar(&self, expr: &Expr, scope: &Scope<'a>) -> Option<Scalar> {
        let value = self.framed(expr, scope, MAX_LOWERING_DEPTH)?;
        self.check_size(&value, 192)?;
        Some(value)
    }

    fn bind(
        &self,
        params: &[&str],
        args: &[Arg],
        caller: &Scope<'_>,
        depth: u32,
    ) -> Option<Symbols> {
        let mut bindings = BTreeMap::new();
        let mut positional = params.iter();
        for arg in args {
            let name = match &arg.name {
                Some(name) if params.contains(&name.text.as_str()) => name.text.as_str(),
                Some(_) => return None,
                None => positional.find(|name| !bindings.contains_key(**name))?,
            };
            let value = self
                .guards
                .certified(|| self.expr(&arg.value, caller, depth))??;
            if bindings.insert(name.into(), value).is_some() {
                return None;
            }
        }
        Some(bindings)
    }

    fn require_arguments(&self, value: Scalar, checks: &[&Scalar]) -> Option<Scalar> {
        if checks.is_empty() {
            return Some(value);
        }
        // Keep the result shape visible to array operations while retaining strict arguments.
        if let Scalar::Call(Function::Array, items) = value {
            return Some(Scalar::array(
                items
                    .into_iter()
                    .map(|item| self.require_arguments(item, checks))
                    .collect::<Option<_>>()?,
            ));
        }
        let mut terms = checks
            .iter()
            .map(|arg| self.clone_scalar(arg))
            .collect::<Option<Vec<_>>>()?;
        terms.push(value);
        Some(Scalar::Call(Function::CheckDomain, terms))
    }

    fn subject(&self, expr: &Expr, scope: &Scope<'_>) -> Option<Theory<'a>> {
        let (name, args) = match &expr.kind {
            ExprKind::Name(path) => (path.dotted(), [].as_slice()),
            ExprKind::Call { callee, args } => (callee.dotted(), args.as_slice()),
            _ => return None,
        };
        let theory = self.program.theories.get(&name)?;
        let params = self.bind(
            &param_names(&theory.params),
            args,
            scope,
            MAX_LOWERING_DEPTH,
        )?;
        let mut bound = scope
            .parameters
            .as_ref()
            .map(|t| (*t.params).clone())
            .unwrap_or_default();
        bound.extend(params);
        Some(Theory {
            decl: theory,
            params: Rc::new(bound),
        })
    }

    fn reference(
        &self,
        path: &Path,
        arguments: Arguments<'_>,
        caller: &Scope<'_>,
        depth: u32,
    ) -> Option<Scalar> {
        // A role read in a bridge arm is the sibling arm that produces it.
        let role = path.role_ref();
        let (theory, bridge, name) = match path.segments.as_slice() {
            _ if role.is_some() => (caller.theory, caller.bridge, ""),
            [name] => (
                caller.owner(self.program, path),
                caller.bridge,
                name.text.as_str(),
            ),
            [_, name] => (
                Some(caller.owner(self.program, path)?),
                None,
                name.text.as_str(),
            ),
            _ => return None,
        };
        let args = match arguments {
            Arguments::Reference => &[][..],
            Arguments::Call(args) => args,
        };
        let unqualified = path.segments.len() == 1;
        if unqualified
            && let Some(input) = caller.certified.and_then(|table| table.functions.get(name))
        {
            return input.apply(self, arguments, caller, depth);
        }
        if unqualified
            && !path.declaration
            && let Some(binding) = caller.captured_lets.get(name)
        {
            return match arguments {
                Arguments::Reference => {
                    let (value, captured) = binding.as_ref();
                    let mut scope = captured.scope(self.program, caller.ranges.clone())?;
                    scope.theory = caller.theory;
                    scope.instance = caller.instance;
                    scope.parameters = caller.parameters.clone();
                    self.expr(value, &scope, depth)
                }
                Arguments::Call(_) => None,
            };
        }
        if unqualified
            && !path.declaration
            && let Some(value) = caller.locals.get(name)
        {
            return match arguments {
                Arguments::Reference => {
                    if let Some(checks) = caller.let_checks.get(name) {
                        // A branch can certify a guard the binding's original range could not.
                        if !self.guards.coordinates.borrow().is_empty()
                            || (matches!(checks.effects.failure, Some((_, false)))
                                && !Rc::ptr_eq(&checks.scope.ranges, &caller.ranges))
                        {
                            let mut scope = checks.scope.clone();
                            scope.ranges = Rc::clone(&caller.ranges);
                            return self.expr(checks.value, &scope, depth);
                        }
                        self.guards.include(checks.effects.clone());
                    }
                    self.clone_scalar(value)
                }
                Arguments::Call(_) => None,
            };
        }
        if unqualified
            && !path.declaration
            && (caller.rows.contains_key(name) || caller.theories.contains_key(name))
        {
            return None;
        }
        if let Some(role) = role {
            if let Some(symbol) = caller.locals.get(&path.dotted()) {
                return if args.is_empty() {
                    self.clone_scalar(symbol)
                } else {
                    Some(Scalar::Call(
                        Function::Parameter(plumb_syntax::ast::ROLE_REF.into(), role.into()),
                        self.call_args(args, caller, depth)?,
                    ))
                };
            }
            let arm = bridge?.arm(role)?;
            let bridge = bridge?;
            self.spend_definition()?;
            let names = self.program.arm_arguments(role, arm);
            let locals = self.bind(&names, args, &caller.unpruned_call_inputs(&arm.body), depth)?;
            if locals.len() != names.len() {
                return None;
            }
            let locals = if arm.binders.is_empty() {
                locals
                    .into_iter()
                    .map(|(key, value)| (format!("@unused:{key}"), value))
                    .collect()
            } else {
                locals
            };
            return self.framed_call(
                &arm.body,
                &Scope {
                    locals,
                    theory,
                    bridge: Some(bridge),
                    ..caller.global()
                },
                depth,
            );
        }
        if let Some(theory) = theory {
            // Definitions are lexical. An inherited parameter, however, may now
            // denote a definition on the instance whose values we are expanding.
            let active = caller.parameters.as_ref().map(|t| t.decl);
            let instance = self
                .program
                .member_instance(caller.instance, active, theory);
            let theory = if instance.name != theory.name
                && self.program.reads_parameter(
                    theory,
                    name,
                    matches!(arguments, Arguments::Call(_)),
                ) {
                instance
            } else {
                theory
            };
            if let Some(param) = theory.params.iter().find(|param| param.name.text == name) {
                let frame = caller
                    .parameters
                    .as_ref()
                    .filter(|f| f.decl.name == theory.name);
                if matches!(arguments, Arguments::Call(_)) && type_is(&param.ty, "Function") {
                    let args = self.call_args(args, caller, depth)?;
                    return Some(Scalar::Call(
                        Function::Parameter(theory.name.clone(), name.into()),
                        args,
                    ));
                }
                if matches!(arguments, Arguments::Reference)
                    || (args.is_empty() && self.program.parameter_replaces_def(theory, name))
                {
                    if let Some(value) = frame.and_then(|f| f.params.get(name)) {
                        return self.clone_scalar(value);
                    }
                    return Some(Scalar::Variable(format!("@param:{}.{name}", theory.name)));
                }
            }
            if let Some(def) = theory.defs.get(name) {
                if self.candidate_only
                    && !self.program.candidate_files.contains(&def.body.span.file)
                {
                    let args = self.call_args(args, caller, depth)?;
                    return Some(if args.is_empty() {
                        Scalar::Variable(format!("@lib:{}.{name}", theory.name))
                    } else {
                        Scalar::Call(Function::Parameter(theory.name.clone(), name.into()), args)
                    });
                }
                self.spend_definition()?;
                let locals = self.bind(
                    &param_names(&def.params),
                    args,
                    &caller.unpruned_call_inputs(&def.body),
                    depth,
                )?;
                if locals.len() != def.params.len() {
                    return None;
                }
                return self.definition(
                    name,
                    def,
                    &Scope {
                        locals,
                        theory: Some(theory),
                        instance: Some(instance),
                        ..caller.global()
                    },
                    depth,
                );
            }
        }
        if !unqualified {
            return None;
        }
        if matches!(arguments, Arguments::Reference)
            && let Some(symbol) = caller.formal_readings.and_then(|m| m.get(name))
        {
            return self.clone_scalar(symbol);
        }
        if let Some(def) = self.program.defs.get(name) {
            if self.candidate_only
                && !self
                    .program
                    .candidate_files
                    .contains(&def.def.body.span.file)
            {
                let args = self.call_args(args, caller, depth)?;
                return Some(if args.is_empty() {
                    Scalar::Variable(format!("@lib:{name}"))
                } else {
                    Scalar::Call(Function::Parameter("@lib".into(), name.into()), args)
                });
            }
            self.spend_definition()?;
            let locals = self.bind(
                &param_names(&def.def.params),
                args,
                &caller.unpruned_call_inputs(&def.def.body),
                depth,
            )?;
            if locals.len() != def.def.params.len() {
                return None;
            }
            return self.definition(
                name,
                &def.def,
                &Scope {
                    locals,
                    ..caller.global()
                },
                depth,
            );
        }
        if matches!(arguments, Arguments::Reference)
            && let Some(convention) = self.program.conventions.get(name)
        {
            if self.candidate_only && !self.program.candidate_files.contains(&convention.span.file)
            {
                return Some(Scalar::Variable(format!("@lib:{name}")));
            }
            self.spend_definition()?;
            return self.framed(&convention.value, &caller.global(), depth);
        }
        if matches!(arguments, Arguments::Reference)
            && let Some(matrix) = self.artifacts.and_then(|artifacts| {
                structured::matrix(self.program, artifacts, name, |cells| {
                    self.spend_nodes(cells).is_some()
                })
            })
        {
            return Some(match matrix {
                Ok(structured::Matrix { rows, scale }) => Scalar::array(
                    rows.into_iter()
                        .map(|row| {
                            Scalar::array(
                                row.into_iter()
                                    .map(|entry| Scalar::quantity(entry, scale.clone()))
                                    .collect(),
                            )
                        })
                        .collect(),
                ),
                Err(failure) => Scalar::invalid(failure),
            });
        }
        if let Arguments::Call(_) = arguments
            && let Some(call) = path
                .builtin_ref()
                .and_then(|n| InterpolationCall::parse(n, args))
        {
            let tables = BTreeMap::new();
            let cell_scope = caller.global();
            let grid = structured::grid(
                self.program,
                self.typed_tables.unwrap_or(&tables),
                &call,
                |error| matches!(error, Failure::Domain(_)),
                |cell| {
                    let unresolved =
                        Failure::Unresolved("cannot certify an exact interpolation grid cell");
                    let value = self.framed(cell, &cell_scope, depth).ok_or(unresolved)?;
                    if let Some(exact) = value.exact() {
                        return Ok(exact);
                    }
                    let failure = Cell::new(None);
                    value.interval_recording(&|_| Ok(None), &failure);
                    match failure.get() {
                        Some(error @ Failure::Domain(_)) => Err(error),
                        _ => Err(unresolved),
                    }
                },
            );
            let (grid, x_scale, y_scale) = match grid {
                Ok((grid, _, _)) if self.typed_tables.is_none() && !grid.has_exact_ordinates() => {
                    return None;
                }
                Ok((grid, x, y)) => (Ok(Rc::new(grid)), x, y),
                Err(_) if self.typed_tables.is_none() => return None,
                Err(failure) => (Err(failure), UnitScale::one(), UnitScale::one()),
            };
            let normalize = |value: Scalar, scale: UnitScale| {
                Scalar::binary(BinOp::Div, value, Scalar::quantity(q_one(), scale))
            };
            let x = normalize(self.expr(call.x, caller, depth)?, x_scale);
            let mut values = vec![x];
            if let Some(e) = call.bound {
                values.push(normalize(self.expr(e, caller, depth)?, y_scale.clone()));
            }
            let raw = Scalar::call(Function::Interp(grid), values);
            return Some(Scalar::binary(
                BinOp::Mul,
                raw,
                Scalar::quantity(q_one(), y_scale),
            ));
        }
        match arguments {
            Arguments::Reference if path.declaration => None,
            Arguments::Reference => {
                self.bindings
                    .get(name)
                    .cloned()
                    .or_else(|| match path.builtin_ref() {
                        Some("pi") if self.exact_pi => {
                            Some(Scalar::Call(Function::UnitPi, Vec::new()))
                        }
                        Some("pi") => Some(Scalar::Call(Function::Pi, Vec::new())),
                        Some("ones") => Some(Scalar::int(1)),
                        _ => None,
                    })
            }
            Arguments::Call(_)
                if path.builtin_ref() == Some("len")
                    && let [arg] = args
                    && let ExprKind::Name(source) = &arg.value.kind
                    && (source.declaration || !caller.locals.contains_key(&source.dotted()))
                    && self.program.is_table_name(source, caller.theory)
                    && let Some(table) = Table::get(
                        &arg.value,
                        self.program,
                        self.typed_tables
                            .or_else(|| caller.statistic.map(derivative::Statistic::tables)),
                    ) =>
            {
                Some(Scalar::int(table.len() as i128))
            }
            Arguments::Call(_) => Some(Scalar::builtin(
                &self.program.units,
                path.builtin_ref()?,
                self.call_args(args, caller, depth)?,
            )),
        }
    }

    fn call_args(&self, args: &[Arg], caller: &Scope<'_>, depth: u32) -> Option<Vec<Scalar>> {
        args.iter()
            .map(|arg| self.expr(&arg.value, caller, depth))
            .collect()
    }
}

pub(super) fn parameter_symbol(symbol: &str) -> Option<(&str, &str)> {
    symbol.strip_prefix("@param:")?.rsplit_once('.')
}

fn param_names(params: &[Param]) -> Vec<&str> {
    params
        .iter()
        .map(|param| param.name.text.as_str())
        .collect()
}

fn type_is(ty: &Type, expected: &str) -> bool {
    matches!(ty, Type::Named { name, .. } if name.text == expected)
}

// Expanded expressions keep lexical bindings and source spans out of algebraic comparisons.
#[derive(Clone, Debug, PartialEq, Eq)]
#[doc(hidden)]
pub enum Scalar {
    Number(Q),
    Variable(String),
    Sum(Rc<Self>, Rc<Self>),
    Difference(Rc<Self>, Rc<Self>),
    Product(Rc<Self>, Rc<Self>),
    Quotient(Rc<Self>, Rc<Self>),
    Power(Rc<Self>, Rc<Self>),
    Call(Function, Vec<Self>),
    Integral {
        variable: String,
        lo: Rc<Self>,
        hi: Rc<Self>,
        body: Rc<Self>,
    },
    Unsupported,
}

// Derived order, except that rationals compare by value cheaply and shared subterms short-circuit.
impl Ord for Scalar {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        use Scalar::*;
        fn shared(a: &Rc<Scalar>, b: &Rc<Scalar>) -> std::cmp::Ordering {
            if Rc::ptr_eq(a, b) {
                std::cmp::Ordering::Equal
            } else {
                a.cmp(b)
            }
        }
        match (self, other) {
            (Number(a), Number(b)) => q_cmp(a, b),
            (Variable(a), Variable(b)) => a.cmp(b),
            (Sum(a, b), Sum(c, d))
            | (Difference(a, b), Difference(c, d))
            | (Product(a, b), Product(c, d))
            | (Quotient(a, b), Quotient(c, d))
            | (Power(a, b), Power(c, d)) => shared(a, c).then_with(|| shared(b, d)),
            (Call(f, a), Call(g, b)) => f.cmp(g).then_with(|| a.cmp(b)),
            (
                Integral {
                    variable: v,
                    lo: a,
                    hi: b,
                    body: c,
                },
                Integral {
                    variable: w,
                    lo: d,
                    hi: e,
                    body: f,
                },
            ) => v
                .cmp(w)
                .then_with(|| shared(a, d))
                .then_with(|| shared(b, e))
                .then_with(|| shared(c, f)),
            (Unsupported, Unsupported) => std::cmp::Ordering::Equal,
            (
                Number(_)
                | Variable(_)
                | Sum(..)
                | Difference(..)
                | Product(..)
                | Quotient(..)
                | Power(..)
                | Call(..)
                | Integral { .. }
                | Unsupported,
                _,
            ) => self.rank().cmp(&other.rank()),
        }
    }
}

impl PartialOrd for Scalar {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[doc(hidden)]
pub enum Function {
    CheckDomain,
    Let(String),
    Root(String),
    Array,
    Index,
    Len,
    Interp(Result<Rc<Grid>, Failure>),
    Invalid(Failure),
    Lookup(String),
    RowIndex(String),
    IntegerFold(String, bool),
    TableError(TableError),
    Choice,
    Compare(CmpOp),
    And,
    Or,
    Not,
    Elementary(Elementary),
    Sqrt,
    Abs,
    Min,
    Max,
    Mod,
    Exp,
    Ln,
    Log10,
    Pi,
    /// An exact pi factor from a unit scale or from `pi` in an `exact_rational` claim.
    UnitPi,
    Opaque(String),
    Parameter(String, String),
}

#[doc(hidden)]
pub mod derivative;
pub(crate) use derivative::{
    calculus, independent_of_arguments, independent_of_inputs, polynomial_integral,
    stationary_centres,
};
pub use derivative::{collect_non_structural_terms, effective_parameters};

fn hoist_integral_invariants(
    expr: &Scalar,
    bound: &mut BTreeSet<String>,
    hoisted: &mut BTreeMap<String, Interval>,
    vars: &dyn Fn(&str) -> Result<Option<Interval>, Failure>,
    uncertainty: &Cell<u64>,
    tables: &TableEvaluation,
) -> (Scalar, bool) {
    let eval_invariant =
        |candidate: &Scalar, hoisted: &mut BTreeMap<String, Interval>| -> Option<Scalar> {
            let prev_table_err = tables.error.take();
            let before_unc = uncertainty.get();
            let local_failure = Cell::new(None);
            let value = candidate.interval_tracking(
                &|n| {
                    if let Some(iv) = hoisted.get(n) {
                        Ok(Some(iv.clone()))
                    } else {
                        vars(n)
                    }
                },
                &local_failure,
                uncertainty,
                tables,
            );
            let new_table_err = tables.error.take();
            if let Some(err) = prev_table_err {
                tables.fail::<()>(err);
            }
            if local_failure.get().is_none()
                && new_table_err.is_none()
                && uncertainty.get() == before_unc
                && let Some(iv) = value
            {
                let key = format!("\0h{}", hoisted.len());
                hoisted.insert(key.clone(), iv);
                Some(Scalar::Variable(key))
            } else {
                uncertainty.set(before_unc);
                None
            }
        };

    match expr {
        Scalar::Number(_) => (expr.clone(), false),
        Scalar::Variable(name) => {
            if bound.contains(name.as_str()) {
                (expr.clone(), true)
            } else if hoisted.contains_key(name.as_str()) {
                (expr.clone(), false)
            } else if let Some(replacement) = eval_invariant(expr, hoisted) {
                (replacement, false)
            } else {
                (expr.clone(), false)
            }
        }
        Scalar::Sum(a, b)
        | Scalar::Difference(a, b)
        | Scalar::Product(a, b)
        | Scalar::Quotient(a, b)
        | Scalar::Power(a, b) => {
            let (ha, da) = hoist_integral_invariants(a, bound, hoisted, vars, uncertainty, tables);
            let (hb, db) = hoist_integral_invariants(b, bound, hoisted, vars, uncertainty, tables);
            let rebuilt = match expr {
                Scalar::Sum(_, _) => Scalar::Sum(Rc::new(ha), Rc::new(hb)),
                Scalar::Difference(_, _) => Scalar::Difference(Rc::new(ha), Rc::new(hb)),
                Scalar::Product(_, _) => Scalar::Product(Rc::new(ha), Rc::new(hb)),
                Scalar::Quotient(_, _) => Scalar::Quotient(Rc::new(ha), Rc::new(hb)),
                Scalar::Power(_, _) => Scalar::Power(Rc::new(ha), Rc::new(hb)),
                _ => unreachable!(),
            };
            if !da
                && !db
                && let Some(replacement) = eval_invariant(&rebuilt, hoisted)
            {
                return (replacement, false);
            }
            (rebuilt, da || db)
        }
        Scalar::Call(Function::Let(name), args) if args.len() == 2 => {
            let (hval, dval) =
                hoist_integral_invariants(&args[0], bound, hoisted, vars, uncertainty, tables);
            let let_iv = if !dval {
                match &hval {
                    Scalar::Number(q) => Some(Interval::point(q.clone())),
                    Scalar::Variable(k) => hoisted.get(k.as_str()).cloned(),
                    _ => None,
                }
            } else {
                None
            };
            if let Some(iv) = let_iv {
                let prev_val = hoisted.insert(name.clone(), iv);
                let was_bound = bound.remove(name.as_str());
                let (hbody, dbody) =
                    hoist_integral_invariants(&args[1], bound, hoisted, vars, uncertainty, tables);
                if was_bound {
                    bound.insert(name.clone());
                }
                match prev_val {
                    Some(old) => {
                        hoisted.insert(name.clone(), old);
                    }
                    None => {
                        hoisted.remove(name.as_str());
                    }
                }
                let rebuilt = Scalar::Call(Function::Let(name.clone()), vec![hval, hbody]);
                if !dbody && let Some(replacement) = eval_invariant(&rebuilt, hoisted) {
                    return (replacement, false);
                }
                (rebuilt, dbody)
            } else {
                let inserted = bound.insert(name.clone());
                let (hbody, _) =
                    hoist_integral_invariants(&args[1], bound, hoisted, vars, uncertainty, tables);
                if inserted {
                    bound.remove(name.as_str());
                }
                (
                    Scalar::Call(Function::Let(name.clone()), vec![hval, hbody]),
                    true,
                )
            }
        }
        Scalar::Call(
            f @ (Function::Elementary(_)
            | Function::Sqrt
            | Function::Abs
            | Function::Min
            | Function::Max
            | Function::Mod
            | Function::Exp
            | Function::Ln
            | Function::Log10
            | Function::Pi
            | Function::UnitPi),
            args,
        ) => {
            let mut dep = false;
            let mut hargs = Vec::with_capacity(args.len());
            for arg in args {
                let (h, d) =
                    hoist_integral_invariants(arg, bound, hoisted, vars, uncertainty, tables);
                dep |= d;
                hargs.push(h);
            }
            let rebuilt = Scalar::Call(f.clone(), hargs);
            if !dep && let Some(replacement) = eval_invariant(&rebuilt, hoisted) {
                return (replacement, false);
            }
            (rebuilt, dep)
        }
        // Leave conditionals, table lookups, domain checks, and nested folds untouched so
        // untaken branches are never evaluated speculatively.
        _ => (expr.clone(), true),
    }
}

pub(crate) const CHEBYSHEV_DEGREE: &str = "`chebyshev` needs an exact integer degree from 0 to 64";

/// Power-basis coefficients of the Chebyshev polynomial T_n, from T_{k+1} = 2x T_k - T_{k-1}.
fn chebyshev_coefficients(n: &Q) -> Option<Vec<Q>> {
    let n = n
        .is_integer()
        .then(|| n.numer().to_usize())
        .flatten()
        .filter(|n| *n <= plumb_syntax::ast::MAX_CHEBYSHEV_DEGREE)?;
    let (mut previous, mut current) = (vec![q_one()], vec![q_zero(), q_one()]);
    if n == 0 {
        return Some(previous);
    }
    for _ in 1..n {
        let mut next = vec![q_zero(); current.len() + 1];
        for (k, c) in current.iter().enumerate() {
            next[k + 1] += c * q_int(2);
        }
        for (k, c) in previous.iter().enumerate() {
            next[k] -= c;
        }
        previous = std::mem::replace(&mut current, next);
    }
    Some(current)
}

fn integer(value: &Q) -> Option<i32> {
    value.is_integer().then(|| value.numer().to_i32()).flatten()
}

fn rational_bits(value: &Q) -> u64 {
    value.numer().bits().max(value.denom().bits())
}

fn power_fits(bits: u64, power: u64) -> bool {
    power <= u64::from(MAX_POWER) && bits.saturating_mul(power) <= MAX_RATIONAL_BITS
}

fn interval_bits(value: &Interval) -> u64 {
    rational_bits(&value.lo).max(rational_bits(&value.hi))
}

fn exact_power(base: &Q, power: &Q) -> Option<Q> {
    let n = power.numer().to_i32()?;
    if !power_fits(rational_bits(base), u64::from(n.unsigned_abs())) {
        return None;
    }
    match power.denom().to_u32()? {
        1 => q_pow_i32(base, n),
        2 => q_pow_i32(&exact_sqrt(base)?, n),
        _ => None,
    }
}

fn jet_exp(a: &Jet6) -> Option<Jet6> {
    let mut out = Jet6::constant(a.c[0].try_exp()?);
    for k in 1..out.c.len() {
        let sum = (1..=k).fold(Interval::from_int(0), |sum, j| {
            let term = a.c[j]
                .mul(&out.c[k - j])
                .mul(&Interval::from_int(j as i128));
            sum.add(&term)
        });
        out.c[k] = sum.mul(&Interval::point(q_rat(1, k as i128)));
    }
    Some(out)
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum ArithmeticScope {
    #[default]
    Expression,
    PowerDomainsOnly,
    GuardedArguments,
}

#[derive(Default)]
struct TableEvaluation {
    error: RefCell<Option<TableError>>,
    steps: Cell<usize>,
    arithmetic: ArithmeticScope,
}

impl TableEvaluation {
    fn record<T>(&self, result: Result<T, TableError>) -> Option<T> {
        match result {
            Ok(value) => Some(value),
            Err(error) => {
                if !matches!(*self.error.borrow(), Some(TableError::Domain(_))) {
                    self.error.replace(Some(error));
                }
                None
            }
        }
    }

    fn fail<T>(&self, error: TableError) -> Option<T> {
        self.record(Err(error))
    }

    fn require_domain(&self, invalid: bool, detail: &str) -> Option<()> {
        if self.arithmetic == ArithmeticScope::GuardedArguments && invalid {
            return self.fail(TableError::Domain(detail.into()));
        }
        Some(())
    }

    fn spend(&self, count: usize) -> Option<()> {
        let steps = self.steps.get() + count;
        if steps > MAX_LOWERING_NODES {
            return self.fail(TableError::WorkLimit(steps_exhausted()));
        }
        self.steps.set(steps);
        Some(())
    }

    fn finish<T>(self, value: Option<T>) -> Result<Option<T>, TableError> {
        match (value, self.error.into_inner()) {
            (None, Some(error)) => Err(error),
            (value, _) => Ok(value),
        }
    }

    fn matching_row(
        &self,
        name: &str,
        args: &[Scalar],
        mut truth: impl FnMut(&Scalar) -> Option<bool>,
    ) -> Option<usize> {
        let mut matched = LookupMatch::default();
        self.spend(args.len() / 2)?;
        for (i, [predicate, _]) in args.as_chunks::<2>().0.iter().enumerate() {
            let test = truth(predicate);
            let test = match self.error.take() {
                Some(error @ TableError::Domain(_)) => return self.fail(error),
                Some(TableError::Indeterminate(_) | TableError::WorkLimit(_)) => None,
                None => test,
            };
            matched.record(i, test);
        }
        self.record(matched.finish(name))
    }
}

type ExactBinaryOp = fn((Q, i32), (Q, i32)) -> Option<(Q, i32)>;

impl Scalar {
    fn rank(&self) -> u8 {
        match self {
            Self::Number(_) => 0,
            Self::Variable(_) => 1,
            Self::Sum(..) => 2,
            Self::Difference(..) => 3,
            Self::Product(..) => 4,
            Self::Quotient(..) => 5,
            Self::Power(..) => 6,
            Self::Call(..) => 7,
            Self::Integral { .. } => 8,
            Self::Unsupported => 9,
        }
    }

    fn table_error(error: TableError) -> Self {
        Self::Call(Function::TableError(error), Vec::new())
    }

    fn has_table_operation(&self) -> bool {
        let mut found = false;
        self.visit_while(&mut |node| {
            found |= matches!(
                node,
                Self::Call(
                    Function::Lookup(_)
                        | Function::RowIndex(_)
                        | Function::IntegerFold(..)
                        | Function::TableError(_),
                    _
                )
            );
            !found
        });
        found
    }

    #[doc(hidden)]
    pub fn int(value: i128) -> Self {
        Self::Number(q_int(value))
    }

    /// Whether every evaluation of `self` also evaluates `target`, so its domain is already enforced.
    fn always_evaluates(&self, target: &Self) -> bool {
        if self == target {
            return true;
        }
        let any = |values: &[&Self]| values.iter().any(|value| value.always_evaluates(target));
        match self {
            Self::Number(_) | Self::Variable(_) | Self::Unsupported => false,
            Self::Sum(a, b)
            | Self::Difference(a, b)
            | Self::Product(a, b)
            | Self::Quotient(a, b)
            | Self::Power(a, b) => any(&[a, b]),
            Self::Integral { lo, hi, .. } => any(&[lo, hi]),
            Self::Call(Function::Choice, args) => match args.as_slice() {
                [g, a, b] => {
                    g.always_evaluates(target)
                        || (a.always_evaluates(target) && b.always_evaluates(target))
                }
                _ => false,
            },
            Self::Call(Function::Let(_), args) => args.last().is_some_and(|body| any(&[body])),
            Self::Call(Function::Root(_), args) => {
                args.iter().take(2).any(|v| v.always_evaluates(target))
            }
            Self::Call(Function::IntegerFold(..), args) => match args.as_slice() {
                [lo, hi, _] => any(&[lo, hi]),
                _ => false,
            },
            Self::Call(Function::RowIndex(_), args) => args.first().is_some_and(|i| any(&[i])),
            Self::Call(Function::Lookup(_) | Function::TableError(_), _) => false,
            Self::Call(_, args) => args.iter().any(|arg| arg.always_evaluates(target)),
        }
    }

    /// `value * exact * pi^pi_pow` in coherent units, with the unit's pi an atom so its powers cancel
    /// exactly and only meet rationals through the certified enclosure of pi.
    pub(crate) fn quantity(value: Q, scale: UnitScale) -> Self {
        let number = Self::Number(value * scale.exact);
        let p = scale.pi_pow;
        if p == 0 {
            return number;
        }
        let pi = Self::Call(Function::UnitPi, Vec::new());
        let pi = if p.unsigned_abs() == 1 {
            pi
        } else {
            Self::binary(BinOp::Pow, pi, Self::int(i128::from(p.unsigned_abs())))
        };
        Self::binary(if p > 0 { BinOp::Mul } else { BinOp::Div }, number, pi)
    }

    fn number(&self) -> Option<&Q> {
        if let Self::Number(value) = self {
            Some(value)
        } else {
            None
        }
    }

    #[doc(hidden)]
    pub fn balanced(op: BinOp, values: Vec<Self>) -> Option<Self> {
        Self::balanced_by(values, |a, b| Self::binary(op, a, b))
    }

    fn balanced_by(values: Vec<Self>, join: impl Fn(Self, Self) -> Self) -> Option<Self> {
        fn combine(
            join: &impl Fn(Scalar, Scalar) -> Scalar,
            values: &mut std::vec::IntoIter<Scalar>,
            len: usize,
        ) -> Scalar {
            if len == 1 {
                return values.next().expect("one term");
            }
            let left = combine(join, values, len / 2);
            let right = combine(join, values, len - len / 2);
            join(left, right)
        }
        let len = values.len();
        (len > 0).then(|| combine(&join, &mut values.into_iter(), len))
    }

    fn array(items: Vec<Self>) -> Self {
        Self::Call(Function::Array, items)
    }

    fn items(&self) -> Option<&[Self]> {
        match self {
            Self::Call(Function::Array, items) => Some(items),
            _ => None,
        }
    }

    fn collect_call_checks<'a>(&'a self, checks: &mut Vec<&'a Self>) {
        match self {
            Self::Number(_) => {}
            Self::Variable(name) if !name.starts_with("@let:") => {}
            Self::Sum(a, b) | Self::Difference(a, b) | Self::Product(a, b) => {
                a.collect_call_checks(checks);
                b.collect_call_checks(checks);
            }
            Self::Call(Function::Array, items) => {
                for item in items {
                    item.collect_call_checks(checks);
                }
            }
            _ => checks.push(self),
        }
    }

    fn invalid(failure: Failure) -> Self {
        Self::Call(Function::Invalid(failure), Vec::new())
    }

    fn dot(a: &[Self], b: &[Self]) -> Option<Self> {
        if a.len() != b.len() {
            return None;
        }
        let terms = a
            .iter()
            .zip(b)
            .map(|(a, b)| Self::binary(BinOp::Mul, a.clone(), b.clone()))
            .collect();
        Self::balanced(BinOp::Add, terms)
    }

    fn subscript(base: Self, index: Self) -> Option<Self> {
        if matches!(base, Self::Call(Function::Invalid(_), _)) {
            return Some(base);
        }
        let Self::Call(Function::Array, items) = base else {
            return None;
        };
        if items.first()?.items().is_some() {
            let rows: Vec<_> = items.iter().map(Self::items).collect::<Option<_>>()?;
            return Some(Self::array(
                structured::transpose(&rows)?
                    .into_iter()
                    .map(|col| Self::subscript(Self::array(col), index.clone()))
                    .collect::<Option<_>>()?,
            ));
        }
        Some(Self::Call(
            Function::Index,
            std::iter::once(index).chain(items).collect(),
        ))
    }

    #[doc(hidden)]
    pub fn binary(op: BinOp, lhs: Self, rhs: Self) -> Self {
        match (op, lhs.items(), rhs.items()) {
            (BinOp::Add | BinOp::Sub, Some(a), Some(b)) if a.len() == b.len() => {
                return Self::array(
                    a.iter()
                        .zip(b)
                        .map(|(a, b)| Self::binary(op, a.clone(), b.clone()))
                        .collect(),
                );
            }
            (BinOp::Mul | BinOp::Div, Some(a), None) => {
                return Self::array(
                    a.iter()
                        .map(|a| Self::binary(op, a.clone(), rhs.clone()))
                        .collect(),
                );
            }
            (BinOp::Mul, None, Some(b)) => {
                return Self::array(
                    b.iter()
                        .map(|b| Self::binary(op, lhs.clone(), b.clone()))
                        .collect(),
                );
            }
            _ => {}
        }
        if let (Some(a), Some(b)) = (lhs.number(), rhs.number()) {
            if op == BinOp::Pow
                && !a.is_positive()
                && let Err(error) = structured::power_domain(
                    &Interval::point(a.clone()),
                    &Interval::point(b.clone()),
                )
            {
                return Self::invalid(error);
            }
            let value = match op {
                BinOp::Add => Some(a + b),
                BinOp::Sub => Some(a - b),
                BinOp::Mul => Some(a * b),
                BinOp::Div if !b.is_zero() => Some(a / b),
                BinOp::Pow => exact_power(a, b),
                _ => None,
            };
            if let Some(value) = value {
                return if rational_bits(&value) <= MAX_RATIONAL_BITS {
                    Self::Number(value)
                } else {
                    Self::Unsupported
                };
            }
        }
        match op {
            BinOp::Add => Self::Sum(Rc::new(lhs), Rc::new(rhs)),
            BinOp::Sub => Self::Difference(Rc::new(lhs), Rc::new(rhs)),
            BinOp::Mul => Self::Product(Rc::new(lhs), Rc::new(rhs)),
            BinOp::Div => Self::Quotient(Rc::new(lhs), Rc::new(rhs)),
            BinOp::Pow => {
                if let Some(p) = rhs.number()
                    && p.denom() == &2.into()
                {
                    let sqrt = Self::call(Function::Sqrt, vec![lhs]);
                    return Self::binary(
                        BinOp::Pow,
                        sqrt,
                        Self::Number(Q::from_integer(p.numer().clone())),
                    );
                }
                Self::Power(Rc::new(lhs), Rc::new(rhs))
            }
            _ => Self::Unsupported,
        }
    }

    fn in_radians(self, rad: &Self) -> Self {
        let cancel = |x: &Self| {
            let (q, p) = x.exact_pi(&Symbols::new())?;
            let (rad, rad_pi) = rad.exact_pi(&Symbols::new())?;
            if p != rad_pi {
                return None;
            }
            Some(Self::Number(q / rad))
        };
        if let Some(x) = cancel(&self) {
            return x;
        }
        match self {
            Self::Product(a, b) if let Some(x) = cancel(&a) => {
                Self::binary(BinOp::Mul, x, Rc::unwrap_or_clone(b))
            }
            Self::Product(a, b) if let Some(x) = cancel(&b) => {
                Self::binary(BinOp::Mul, Rc::unwrap_or_clone(a), x)
            }
            x => Self::binary(BinOp::Div, x, rad.clone()),
        }
    }

    #[doc(hidden)]
    pub fn builtin(units: &Units, name: &str, args: Vec<Self>) -> Self {
        match (name, args.as_slice()) {
            ("len", [v]) if let Some(items) = v.items() => {
                if items.first().is_some_and(|row| row.items().is_some()) {
                    let rows = items
                        .iter()
                        .map(|row| {
                            Self::call(Function::Len, row.items().unwrap_or_default().to_vec())
                        })
                        .collect();
                    return Self::call(Function::Len, rows);
                }
                return Self::call(Function::Len, items.to_vec());
            }
            ("dot", [u, v]) if let (Some(u), Some(v)) = (u.items(), v.items()) => {
                return Self::dot(u, v).unwrap_or(Self::Unsupported);
            }
            ("transpose", [m]) if let Some(rows) = m.items() => {
                return rows
                    .iter()
                    .map(Self::items)
                    .collect::<Option<Vec<_>>>()
                    .and_then(|rows| structured::transpose(&rows))
                    .map(|rows| Self::array(rows.into_iter().map(Self::array).collect()))
                    .unwrap_or(Self::Unsupported);
            }
            ("matvec", [m, v]) if let (Some(rows), Some(v)) = (m.items(), v.items()) => {
                return rows
                    .iter()
                    .map(|row| Self::dot(row.items()?, v))
                    .collect::<Option<Vec<_>>>()
                    .map(Self::array)
                    .unwrap_or(Self::Unsupported);
            }
            ("chebyshev", [n, x]) => {
                let Some(coefficients) = n.exact().and_then(|n| chebyshev_coefficients(&n)) else {
                    return Self::invalid(Failure::Domain(CHEBYSHEV_DEGREE));
                };
                return Some(coefficients)
                    .and_then(|coefficients| {
                        let terms = coefficients
                            .into_iter()
                            .enumerate()
                            .filter(|(_, c)| !c.is_zero())
                            .map(|(k, c)| {
                                let power =
                                    Self::binary(BinOp::Pow, x.clone(), Self::int(k as i128));
                                Self::binary(BinOp::Mul, Self::Number(c), power)
                            })
                            .collect();
                        Self::balanced(BinOp::Add, terms)
                    })
                    .unwrap_or(Self::Unsupported);
            }
            _ => {}
        }
        if let Some(op) = Elementary::named(name) {
            let Ok([x]) = <[Self; 1]>::try_from(args) else {
                return Self::Unsupported;
            };
            if let Some(value) = x.exact().and_then(|q| op.exact_value(&q)) {
                return Self::Number(value);
            }
            let Some(rad) = unit_symbol_scale(units, "rad") else {
                return Self::Unsupported;
            };
            let rad = Self::quantity(q_one(), rad);
            if !op.circular() {
                let value = Self::call(Function::Elementary(op), vec![x]);
                return if op.inverse() {
                    Self::binary(BinOp::Mul, value, rad)
                } else {
                    value
                };
            }
            let radians = x.in_radians(&rad);
            let radians = radians.exact().map(Self::Number).unwrap_or(radians);
            return Self::call(Function::Elementary(op), vec![radians]);
        }
        let function = match name {
            "sqrt" => Function::Sqrt,
            "abs" => Function::Abs,
            "min" => Function::Min,
            "max" => Function::Max,
            "mod" => Function::Mod,
            "exp" => Function::Exp,
            "ln" => Function::Ln,
            "log10" => Function::Log10,
            name => Function::Opaque(name.into()),
        };
        Self::call(function, args)
    }

    fn call(function: Function, args: Vec<Self>) -> Self {
        if let (Function::Choice, [Self::Number(test), _, _]) = (&function, args.as_slice()) {
            let index = if test.is_zero() { 2 } else { 1 };
            return args.into_iter().nth(index).expect("choice arm");
        }
        if let (Function::Choice, [test, a, b]) = (&function, args.as_slice())
            && let (Some(a), Some(b)) = (a.items(), b.items())
            && a.len() == b.len()
        {
            return Self::array(
                a.iter()
                    .zip(b)
                    .map(|(a, b)| {
                        Self::call(Function::Choice, vec![test.clone(), a.clone(), b.clone()])
                    })
                    .collect(),
            );
        }
        if let Some(values) = args.iter().map(Self::number).collect::<Option<Vec<_>>>()
            && let Some(value) = exact_call(&function, &values)
        {
            return Self::Number(value);
        }
        Self::Call(function, args)
    }

    fn exact(&self) -> Option<Q> {
        self.exact_at(&Symbols::new())
    }

    fn closed_truth(&self, vars: &BTreeMap<String, Interval>) -> Option<bool> {
        self.exact().map(|value| !value.is_zero()).or_else(|| {
            let range = self.interval(vars)?;
            range.is_point().then(|| !range.is_zero())
        })
    }

    fn restrict_branch(
        &self,
        vars: &dyn Fn(&str) -> Option<Interval>,
        yes: bool,
    ) -> Option<(&str, Interval)> {
        let Self::Call(Function::Compare(op), args) = self else {
            return None;
        };
        let (name, limit, op) = match args.as_slice() {
            [Self::Variable(name), rhs] => (name, rhs.exact()?, *op),
            [lhs, Self::Variable(name)] => {
                let reverse = match op {
                    CmpOp::Lt => CmpOp::Gt,
                    CmpOp::Le => CmpOp::Ge,
                    CmpOp::Gt => CmpOp::Lt,
                    CmpOp::Ge => CmpOp::Le,
                    other => *other,
                };
                (name, lhs.exact()?, reverse)
            }
            _ => return None,
        };
        Some((name, vars(name)?.restrict(op, &limit, yes)))
    }

    fn truth_in(&self, ranges: &BTreeMap<String, Interval>) -> Option<bool> {
        if let Some(value) = self.exact() {
            return Some(!value.is_zero());
        }
        let value = self.interval(ranges)?;
        value.is_point().then(|| !value.is_zero())
    }

    fn exact_at(&self, points: &Symbols) -> Option<Q> {
        self.exact_pi(points)
            .and_then(|(value, pi_pow)| (pi_pow == 0).then_some(value))
    }

    /// The exact rational `q` and power of pi `p` of `q * pi^p`, when the powers of pi of every sum agree.
    fn exact_pi(&self, points: &Symbols) -> Option<(Q, i32)> {
        self.exact_with(&|name| Some((points.get(name)?.number()?.clone(), 0)))
    }

    fn exact_with(&self, vars: &dyn Fn(&str) -> Option<(Q, i32)>) -> Option<(Q, i32)> {
        self.exact_checked(vars, &TableEvaluation::default())
    }

    fn exact_checked(
        &self,
        vars: &dyn Fn(&str) -> Option<(Q, i32)>,
        tables: &TableEvaluation,
    ) -> Option<(Q, i32)> {
        if tables.steps.get() != 0 {
            tables.spend(1)?;
        }
        let value = match self {
            Self::Number(q) => Some((q.clone(), 0)),
            Self::Variable(name) => vars(name),
            Self::Sum(a, b) => Self::exact_binary(a, b, vars, tables, |a, b| exact_add(a, b, true)),
            Self::Difference(a, b) => {
                Self::exact_binary(a, b, vars, tables, |a, b| exact_add(a, b, false))
            }
            Self::Product(a, b) => Self::exact_binary(a, b, vars, tables, |(a, p), (b, r)| {
                Some((a * b, p.checked_add(r)?))
            }),
            Self::Quotient(a, b) => Self::exact_binary(a, b, vars, tables, |(a, p), (b, r)| {
                (!b.is_zero()).then_some(())?;
                Some((a / b, p.checked_sub(r)?))
            }),
            Self::Power(a, b) => Self::exact_power(a, b, vars, tables),
            Self::Call(f, args) => Self::exact_checked_call(f, args, vars, tables),
            Self::Integral {
                variable,
                lo,
                hi,
                body,
            } => {
                let lo = lo.exact_rational(vars, tables)?;
                let hi = hi.exact_rational(vars, tables)?;
                Some((integrate_poly(body, variable, &lo, &hi)?, 0))
            }
            Self::Unsupported => None,
        }?;
        (rational_bits(&value.0) <= MAX_RATIONAL_BITS).then_some(value)
    }

    fn exact_rational(
        &self,
        vars: &dyn Fn(&str) -> Option<(Q, i32)>,
        tables: &TableEvaluation,
    ) -> Option<Q> {
        let (q, p) = self.exact_checked(vars, tables)?;
        (p == 0 || q.is_zero()).then_some(q)
    }

    #[cfg_attr(debug_assertions, inline(never))]
    fn exact_binary(
        a: &Self,
        b: &Self,
        vars: &dyn Fn(&str) -> Option<(Q, i32)>,
        tables: &TableEvaluation,
        op: ExactBinaryOp,
    ) -> Option<(Q, i32)> {
        op(
            a.exact_checked(vars, tables)?,
            b.exact_checked(vars, tables)?,
        )
    }

    #[cfg_attr(debug_assertions, inline(never))]
    fn exact_power(
        a: &Self,
        b: &Self,
        vars: &dyn Fn(&str) -> Option<(Q, i32)>,
        tables: &TableEvaluation,
    ) -> Option<(Q, i32)> {
        let ((base, p), power) = (
            a.exact_checked(vars, tables)?,
            b.exact_rational(vars, tables)?,
        );
        let scaled = &power * q_int(i128::from(p));
        let pi_pow = scaled.is_integer().then(|| scaled.numer().to_i32())??;
        Some((exact_power(&base, &power)?, pi_pow))
    }

    #[cfg_attr(debug_assertions, inline(never))]
    fn exact_checked_call(
        f: &Function,
        args: &[Self],
        vars: &dyn Fn(&str) -> Option<(Q, i32)>,
        tables: &TableEvaluation,
    ) -> Option<(Q, i32)> {
        let rational = |e: &Scalar| e.exact_rational(vars, tables);
        match (f, args) {
            (Function::CheckDomain, args) => {
                let (body, checks) = args.split_last()?;
                for check in checks {
                    check.exact_checked(vars, tables).map(|_| ()).or_else(|| {
                        check
                            .interval_checked(
                                &|n| {
                                    let (exact, pi_pow) = vars(n)?;
                                    UnitScale { exact, pi_pow }.interval()
                                },
                                tables,
                            )
                            .map(|_| ())
                    })?;
                }
                body.exact_checked(vars, tables)
            }
            (Function::Let(name), args) => {
                let [value, body] = args else {
                    return None;
                };
                let cached = std::cell::OnceCell::new();
                body.exact_checked(
                    &|n| {
                        if n == name {
                            cached
                                .get_or_init(|| value.exact_checked(vars, tables))
                                .clone()
                        } else {
                            vars(n)
                        }
                    },
                    tables,
                )
            }
            (Function::Choice, args) => {
                let [g, a, b] = args else {
                    return None;
                };
                if rational(g)?.is_zero() {
                    b.exact_checked(vars, tables)
                } else {
                    a.exact_checked(vars, tables)
                }
            }
            (Function::Index, args) => {
                let (index, items) = args.split_first()?;
                let mut values = items
                    .iter()
                    .map(|item| item.exact_with(vars))
                    .collect::<Option<Vec<_>>>()?;
                let i = structured::index(&Interval::point(rational(index)?), values.len()).ok()?;
                Some(values.swap_remove(i))
            }
            (Function::Len, args) => {
                args.iter()
                    .try_for_each(|arg| arg.exact_with(vars).map(|_| ()))?;
                Some((q_int(args.len() as i128), 0))
            }
            (Function::Compare(op), args) => {
                let [a, b] = args else {
                    return None;
                };
                let ((a, pa), (b, pb)) = (
                    a.exact_checked(vars, tables)?,
                    b.exact_checked(vars, tables)?,
                );
                (pa == pb || a.is_zero() || b.is_zero())
                    .then(|| (q_int(i128::from(exact_comparison(&a, *op, &b))), 0))
            }
            (Function::Lookup(name), args) => {
                let index =
                    tables.matching_row(name, args, |test| rational(test).map(|t| !t.is_zero()))?;
                args[2 * index + 1].exact_checked(vars, tables)
            }
            (Function::RowIndex(name), args) => {
                let (index, cells) = args.split_first()?;
                let index = rational(index);
                if tables.error.borrow().is_some() {
                    return None;
                }
                let index = tables.record(row_index(name, index.as_ref(), cells.len()))?;
                cells[index].exact_checked(vars, tables)
            }
            (Function::IntegerFold(symbol, product), args) => {
                let [lo, hi, body] = args else {
                    return None;
                };
                let lo = rational(lo);
                let hi = rational(hi);
                if tables.error.borrow().is_some() {
                    return None;
                }
                let (lo, count) = tables.record(integer_range(lo.as_ref(), hi.as_ref()))?;
                tables.spend(count)?;
                let mut total: Option<(Q, i32)> = None;
                for i in 0..count {
                    let index = &lo + q_int(i as i128);
                    let value = body.exact_checked(
                        &|name| {
                            if name == symbol {
                                Some((index.clone(), 0))
                            } else {
                                vars(name)
                            }
                        },
                        tables,
                    )?;
                    total = Some(match total {
                        None => value,
                        Some((q, p)) if *product => (q * value.0, p.checked_add(value.1)?),
                        Some(previous) => exact_add(previous, value, true)?,
                    });
                    if rational_bits(&total.as_ref()?.0) > MAX_RATIONAL_BITS {
                        return None;
                    }
                }
                total.or_else(|| Some((q_int(i128::from(*product)), 0)))
            }
            (Function::TableError(error), _) => tables.fail(error.clone()),
            (Function::UnitPi, []) => Some((q_one(), 1)),
            (f, args) => {
                let values: Vec<_> = args
                    .iter()
                    .map(|arg| arg.exact_checked(vars, tables))
                    .collect::<Option<_>>()?;
                let pi_pow = values.first().map_or(0, |(_, p)| *p);
                let keeps = matches!(f, Function::Abs | Function::Min | Function::Max);
                if values.iter().any(|(_, p)| *p != pi_pow) || (pi_pow != 0 && !keeps) {
                    return None;
                }
                let values: Vec<&Q> = values.iter().map(|(q, _)| q).collect();
                Some((exact_call(f, &values)?, pi_pow))
            }
        }
    }

    fn interval(&self, vars: &BTreeMap<String, Interval>) -> Option<Interval> {
        self.interval_with(&|n| vars.get(n).cloned())
    }

    fn interval_with(&self, vars: &dyn Fn(&str) -> Option<Interval>) -> Option<Interval> {
        self.interval_recording(&|name| Ok(vars(name)), &Cell::new(None))
    }

    fn interval_recording(
        &self,
        vars: &dyn Fn(&str) -> Result<Option<Interval>, Failure>,
        failure: &Cell<Option<Failure>>,
    ) -> Option<Interval> {
        self.interval_tracking(vars, failure, &Cell::new(0), &TableEvaluation::default())
    }

    fn interval_checked(
        &self,
        vars: &dyn Fn(&str) -> Option<Interval>,
        tables: &TableEvaluation,
    ) -> Option<Interval> {
        let failure = Cell::new(None);
        let value = self.interval_tracking(&|n| Ok(vars(n)), &failure, &Cell::new(0), tables);
        if let Some(Failure::Domain(detail)) = failure.get() {
            return tables.fail(TableError::Domain(detail.into()));
        }
        value
    }

    fn interval_tracking(
        &self,
        vars: &dyn Fn(&str) -> Result<Option<Interval>, Failure>,
        failure: &Cell<Option<Failure>>,
        uncertainty: &Cell<u64>,
        tables: &TableEvaluation,
    ) -> Option<Interval> {
        IntervalEvaluation {
            vars,
            failure,
            uncertainty,
            tables,
        }
        .evaluate(self)
    }

    fn jet(&self, vars: &BTreeMap<String, Jet6>) -> Option<Jet6> {
        self.jet_with(&|n| vars.get(n).cloned())
    }
    fn jet_with(&self, vars: &dyn Fn(&str) -> Option<Jet6>) -> Option<Jet6> {
        self.jet_in(vars, false)
    }

    /// With `leibniz`, an integral whose integrand depends on a jet variable is differentiated
    /// under the integral sign; otherwise jets stop at integrals.
    fn jet_in(&self, vars: &dyn Fn(&str) -> Option<Jet6>, leibniz: bool) -> Option<Jet6> {
        JetEvaluation {
            vars,
            leibniz,
            lets: RefCell::default(),
        }
        .run(self, None)
    }

    #[cfg_attr(debug_assertions, inline(never))]
    fn jet_power(base: &Jet6, exponent: &Jet6) -> Option<Jet6> {
        let p = &exponent.c[0];
        if !exponent.c[1..].iter().all(Interval::is_zero) {
            return jet_exp(&base.ln()?.mul(exponent));
        }
        if p.is_point()
            && let Some(d @ (1 | 2)) = p.lo.denom().to_i64()
        {
            let n = p.lo.numer().to_i64()?;
            let bits = base.c.iter().map(interval_bits).max()?;
            power_fits(bits, n.unsigned_abs()).then(|| base.pow_rat(n, d))?
        } else {
            base.pow_constant(p)
        }
    }

    #[cfg_attr(debug_assertions, inline(never))]
    fn jet_comparison(op: CmpOp, a: &Jet6, b: &Jet6) -> Option<Jet6> {
        let (a, b) = (&a.c[0], &b.c[0]);
        if a.hi >= b.lo && b.hi >= a.lo {
            return None;
        }
        Some(Jet6::constant(Interval::from_int(i128::from(
            a.compare(op, b)?,
        ))))
    }

    #[cfg_attr(debug_assertions, inline(never))]
    fn jet_unary(f: &Function, a: &Jet6) -> Option<Jet6> {
        match f {
            Function::Elementary(op) => op.jet(a),
            Function::Abs => a.abs(),
            Function::Sqrt => a.sqrt(),
            Function::Exp => jet_exp(a),
            Function::Ln => a.ln(),
            Function::Log10 => a.ln()?.div(&Jet6::constant(Interval::from_int(10).ln()?)),
            _ => None,
        }
    }

    #[cfg_attr(debug_assertions, inline(never))]
    fn jet_integral(
        variable: &str,
        lo: &Self,
        hi: &Self,
        body: &Self,
        vars: &dyn Fn(&str) -> Option<Jet6>,
    ) -> Option<Jet6> {
        let (lo, hi) = (lo.jet_in(vars, true)?, hi.jet_in(vars, true)?);
        if !lo.is_constant() || !hi.is_constant() {
            return None;
        }
        let integrand = |t: Jet6| {
            body.jet_in(
                &|n| {
                    if n == variable {
                        Some(t.clone())
                    } else {
                        vars(n)
                    }
                },
                true,
            )
        };
        crate::num::leibniz_jet(
            &lo.c[0],
            &hi.c[0],
            |t| integrand(Jet6::constant(t)),
            integrand,
        )
        .ok()
    }

    fn children(&self) -> &[Self] {
        if let Self::Call(_, args) = self {
            args
        } else {
            &[]
        }
    }

    /// Whether an integral's limits read `variable`, directly or through `let` bindings.
    fn moves_integral_limit(&self, variable: &str) -> bool {
        let reads = |value: &Self, names: &BTreeSet<String>| {
            let mut reads = false;
            value.visit(&mut |node| {
                reads |= matches!(node, Self::Variable(name) if names.contains(name));
            });
            reads
        };
        let mut moving = BTreeSet::from([variable.to_owned()]);
        let mut grew = true;
        while grew {
            grew = false;
            self.visit(&mut |node| {
                if let Self::Call(Function::Let(name), args) = node
                    && let [value, _] = args.as_slice()
                    && !moving.contains(name)
                    && reads(value, &moving)
                {
                    moving.insert(name.clone());
                    grew = true;
                }
            });
        }
        let mut moves = false;
        self.visit(&mut |node| {
            if let Self::Integral { lo, hi, .. } = node {
                moves |= reads(lo, &moving) || reads(hi, &moving);
            }
        });
        moves
    }

    fn visit(&self, f: &mut impl FnMut(&Self)) {
        self.visit_while(&mut |v| {
            f(v);
            true
        });
    }

    fn visit_while(&self, f: &mut impl FnMut(&Self) -> bool) {
        if !f(self) {
            return;
        }
        match self {
            Self::Sum(a, b)
            | Self::Difference(a, b)
            | Self::Product(a, b)
            | Self::Quotient(a, b)
            | Self::Power(a, b) => {
                a.visit_while(f);
                b.visit_while(f);
            }
            Self::Integral { lo, hi, body, .. } => {
                lo.visit_while(f);
                hi.visit_while(f);
                body.visit_while(f);
            }
            _ => {
                for arg in self.children() {
                    arg.visit_while(f);
                }
            }
        }
    }

    #[doc(hidden)]
    pub fn contains_integral(&self) -> bool {
        let mut contains = false;
        self.visit(&mut |value| contains |= matches!(value, Self::Integral { .. }));
        contains
    }

    fn is_guard_polynomial(&self) -> bool {
        match self {
            Self::Number(_) => true,
            // A deferred binding can hide an interpolation enclosure.
            Self::Variable(name) => !name.starts_with("@let:"),
            Self::Sum(a, b) | Self::Difference(a, b) | Self::Product(a, b) => {
                a.is_guard_polynomial() && b.is_guard_polynomial()
            }
            _ => false,
        }
    }

    fn uncertain_interpolation(&self) -> bool {
        matches!(self, Self::Call(Function::Interp(Ok(grid)), args)
            if (grid.is_monotone()
                || args.get(1).is_some_and(|bound| !bound.exact().is_some_and(|q| q.is_zero())))
                && self.exact().is_none())
    }
}

/// A lexical scope: an index into an evaluation's binding arena, or `None` for the caller's scope.
type LetScope = Option<usize>;

struct Binding<'s, T> {
    name: &'s str,
    outer: LetScope,
    state: T,
}

fn binding_slot<T>(bindings: &[Binding<'_, T>], mut scope: LetScope, name: &str) -> Option<usize> {
    while let Some(slot) = scope {
        if bindings[slot].name == name {
            return Some(slot);
        }
        scope = bindings[slot].outer;
    }
    None
}

/// A `let` value computed in its defining scope on first read.
struct Thunk<'s, T> {
    value: &'s Scalar,
    cached: Option<T>,
}

type JetOp = fn(&Jet6, &Jet6) -> Option<Jet6>;

enum JetStep<'s> {
    Visit(&'s Scalar, LetScope),
    Binary(JetOp),
    Power,
    KeepLast(usize),
    Choose(&'s Scalar, &'s Scalar, LetScope),
    Compare(CmpOp),
    Logic(&'s Function, usize),
    Unary(&'s Function),
    Select(&'s [Scalar], LetScope),
    Pick(usize, usize),
    Len(usize),
    Cache(usize),
    EndLet(usize),
}

/// Jet evaluation on heap stacks; the first undefined subterm ends the whole walk.
struct JetEvaluation<'a, 's> {
    vars: &'a dyn Fn(&str) -> Option<Jet6>,
    leibniz: bool,
    lets: RefCell<Vec<Binding<'s, Thunk<'s, Option<Jet6>>>>>,
}

impl<'s> JetEvaluation<'_, 's> {
    fn run(&self, root: &'s Scalar, scope: LetScope) -> Option<Jet6> {
        let mark = self.lets.borrow().len();
        let mut steps = vec![JetStep::Visit(root, scope)];
        let mut values = Vec::new();
        while let Some(step) = steps.pop() {
            if self.step(step, &mut steps, &mut values).is_none() {
                let mut lets = self.lets.borrow_mut();
                for step in &steps {
                    if let JetStep::Cache(slot) = step {
                        lets[*slot].state.cached = Some(None);
                    }
                }
                lets.truncate(mark);
                return None;
            }
        }
        values.pop()
    }

    fn read(&self, scope: LetScope, name: &str) -> Option<Jet6> {
        let Some(slot) = binding_slot(&self.lets.borrow(), scope, name) else {
            return (self.vars)(name);
        };
        let pending = {
            let lets = self.lets.borrow();
            let binding = &lets[slot];
            binding
                .state
                .cached
                .is_none()
                .then_some((binding.state.value, binding.outer))
        };
        if let Some((value, outer)) = pending {
            let jet = self.run(value, outer);
            self.lets.borrow_mut()[slot].state.cached = Some(jet);
        }
        self.lets.borrow()[slot].state.cached.clone().flatten()
    }

    fn step(
        &self,
        step: JetStep<'s>,
        steps: &mut Vec<JetStep<'s>>,
        values: &mut Vec<Jet6>,
    ) -> Option<()> {
        let value = match step {
            JetStep::Visit(node, scope) => return self.visit(node, scope, steps, values),
            JetStep::Binary(op) => {
                let b = values.pop()?;
                op(&values.pop()?, &b)?
            }
            JetStep::Power => {
                let base = values.pop()?;
                Scalar::jet_power(&base, &values.pop()?)?
            }
            JetStep::KeepLast(checks) => {
                let body = values.pop()?;
                values.truncate(values.len().checked_sub(checks)?);
                body
            }
            JetStep::Choose(yes, no, scope) => {
                let t = &values.pop()?.c[0];
                if !t.is_point() {
                    return None;
                }
                steps.push(JetStep::Visit(if t.is_zero() { no } else { yes }, scope));
                return Some(());
            }
            JetStep::Compare(op) => {
                let b = values.pop()?;
                Scalar::jet_comparison(op, &values.pop()?, &b)?
            }
            JetStep::Logic(f, count) => {
                let args = values.split_off(values.len().checked_sub(count)?);
                let args: Vec<Interval> = args.into_iter().map(|a| a.c[0].clone()).collect();
                Jet6::constant(interval_call(f, &args)?)
            }
            JetStep::Unary(f) => Scalar::jet_unary(f, &values.pop()?)?,
            JetStep::Select(items, scope) => {
                let index = values.pop()?;
                if index.c[1..].iter().any(|c| !c.is_zero()) {
                    return None;
                }
                let i = structured::index(&index.c[0], items.len()).ok()?;
                steps.push(JetStep::Pick(i, items.len()));
                steps.extend(items.iter().rev().map(|item| JetStep::Visit(item, scope)));
                return Some(());
            }
            JetStep::Pick(i, count) => {
                let mut items = values.split_off(values.len().checked_sub(count)?);
                items.swap_remove(i)
            }
            JetStep::Len(count) => {
                values.truncate(values.len().checked_sub(count)?);
                Jet6::constant(Interval::from_int(count as i128))
            }
            JetStep::Cache(slot) => {
                let jet = values.last()?.clone();
                self.lets.borrow_mut()[slot].state.cached = Some(Some(jet));
                return Some(());
            }
            JetStep::EndLet(slot) => {
                self.lets.borrow_mut().truncate(slot);
                return Some(());
            }
        };
        values.push(value);
        Some(())
    }

    fn visit(
        &self,
        node: &'s Scalar,
        scope: LetScope,
        steps: &mut Vec<JetStep<'s>>,
        values: &mut Vec<Jet6>,
    ) -> Option<()> {
        let mut binary = |a: &'s Rc<Scalar>, b: &'s Rc<Scalar>, op: JetOp| {
            steps.extend([
                JetStep::Binary(op),
                JetStep::Visit(b, scope),
                JetStep::Visit(a, scope),
            ]);
            Some(())
        };
        let value = match node {
            Scalar::Number(q) => Jet6::constant(Interval::point(q.clone())),
            Scalar::Sum(a, b) => return binary(a, b, |a, b| Some(a.add(b))),
            Scalar::Difference(a, b) => return binary(a, b, |a, b| Some(a.sub(b))),
            Scalar::Product(a, b) => return binary(a, b, |a, b| Some(a.mul(b))),
            Scalar::Quotient(a, b) => return binary(a, b, Jet6::div),
            Scalar::Variable(name) => {
                let lets = self.lets.borrow();
                let Some(slot) = binding_slot(&lets, scope, name) else {
                    drop(lets);
                    values.push((self.vars)(name)?);
                    return Some(());
                };
                let binding = &lets[slot];
                match &binding.state.cached {
                    Some(jet) => jet.clone()?,
                    None => {
                        steps.extend([
                            JetStep::Cache(slot),
                            JetStep::Visit(binding.state.value, binding.outer),
                        ]);
                        return Some(());
                    }
                }
            }
            Scalar::Power(a, b) => {
                steps.extend([
                    JetStep::Power,
                    JetStep::Visit(a, scope),
                    JetStep::Visit(b, scope),
                ]);
                return Some(());
            }
            Scalar::Call(f, args) => return self.call(f, args, scope, steps, values),
            Scalar::Integral {
                variable,
                lo,
                hi,
                body,
            } if self.leibniz => {
                Scalar::jet_integral(variable, lo, hi, body, &|name| self.read(scope, name))?
            }
            _ => return None,
        };
        values.push(value);
        Some(())
    }

    fn call(
        &self,
        f: &'s Function,
        args: &'s [Scalar],
        scope: LetScope,
        steps: &mut Vec<JetStep<'s>>,
        values: &mut Vec<Jet6>,
    ) -> Option<()> {
        let visit = |arg| JetStep::Visit(arg, scope);
        match (f, args) {
            (Function::Let(name), [value, body]) => {
                let mut lets = self.lets.borrow_mut();
                let slot = lets.len();
                lets.push(Binding {
                    name,
                    outer: scope,
                    state: Thunk {
                        value,
                        cached: None,
                    },
                });
                steps.extend([JetStep::EndLet(slot), JetStep::Visit(body, Some(slot))]);
            }
            (Function::CheckDomain, _) => {
                let (body, checks) = args.split_last()?;
                steps.extend([JetStep::KeepLast(checks.len()), visit(body)]);
                steps.extend(checks.iter().rev().map(visit));
            }
            (Function::Choice, [g, a, b]) => {
                steps.extend([JetStep::Choose(a, b, scope), visit(g)]);
            }
            (Function::Compare(op), [a, b]) => {
                steps.extend([JetStep::Compare(*op), visit(b), visit(a)]);
            }
            (Function::And | Function::Or | Function::Not, _) => {
                steps.push(JetStep::Logic(f, args.len()));
                steps.extend(args.iter().rev().map(visit));
            }
            (
                Function::Elementary(_)
                | Function::Abs
                | Function::Sqrt
                | Function::Exp
                | Function::Ln
                | Function::Log10,
                [a],
            ) => steps.extend([JetStep::Unary(f), visit(a)]),
            (Function::Pi | Function::UnitPi, []) => {
                values.push(Jet6::constant(interval_call(f, &[])?));
            }
            (Function::Index, [index, items @ ..]) => {
                steps.extend([JetStep::Select(items, scope), visit(index)]);
            }
            (Function::Len, _) => {
                steps.push(JetStep::Len(args.len()));
                steps.extend(args.iter().rev().map(visit));
            }
            _ => return None,
        }
        Some(())
    }
}

type IntervalLets<'s> =
    RefCell<Vec<Binding<'s, Thunk<'s, (Result<Option<Interval>, Failure>, bool)>>>>;

enum Combine<'s> {
    Binary(fn(&Interval, &Interval) -> Interval),
    Quotient,
    Power,
    CheckDomain(usize),
    Call(&'s Function, &'s [Scalar]),
}

enum IntervalStep<'s> {
    Visit(&'s Scalar, LetScope),
    TakeTableError,
    RestoreTableError,
    Settle {
        slot: usize,
        before: u64,
        failure: Option<Failure>,
    },
    Read(usize),
    EndLet(usize),
    Combine(Combine<'s>),
}

struct IntervalEvaluation<'a> {
    vars: &'a dyn Fn(&str) -> Result<Option<Interval>, Failure>,
    failure: &'a Cell<Option<Failure>>,
    uncertainty: &'a Cell<u64>,
    tables: &'a TableEvaluation,
}

impl IntervalEvaluation<'_> {
    fn with_vars<'a>(
        &'a self,
        vars: &'a dyn Fn(&str) -> Result<Option<Interval>, Failure>,
    ) -> IntervalEvaluation<'a> {
        IntervalEvaluation { vars, ..*self }
    }

    fn operand(&self, value: &Scalar) -> Option<Interval> {
        let previous = self.tables.error.take();
        let result = self.evaluate(value);
        if let Some(error) = previous {
            self.tables.fail::<()>(error);
        }
        result
    }

    fn operands(&self, a: &Scalar, b: &Scalar) -> Option<(Interval, Interval)> {
        let (a, b) = (self.operand(a), self.operand(b));
        Some((a?, b?))
    }

    fn record(&self, result: Result<Interval, Failure>) -> Option<Interval> {
        result
            .map_err(|err| {
                if self.failure.get().is_none() || matches!(err, Failure::Domain(_)) {
                    self.failure.set(Some(err));
                }
            })
            .ok()
    }

    fn values(&self, items: &[Scalar]) -> Option<Vec<Interval>> {
        let mut complete = true;
        let values = items
            .iter()
            .filter_map(|item| {
                let value = self.operand(item);
                complete &= value.is_some();
                value
            })
            .collect::<Vec<_>>();
        complete.then_some(values)
    }

    fn evaluate(&self, scalar: &Scalar) -> Option<Interval> {
        self.run(&RefCell::default(), scalar, None)
    }

    fn run<'s>(
        &self,
        lets: &IntervalLets<'s>,
        root: &'s Scalar,
        scope: LetScope,
    ) -> Option<Interval> {
        let mut steps = vec![IntervalStep::Visit(root, scope)];
        let mut values = Vec::new();
        let mut table_errors = Vec::new();
        while let Some(step) = steps.pop() {
            let value = match step {
                IntervalStep::Visit(node, scope) => {
                    if self.tables.steps.get() == 0 || self.tables.spend(1).is_some() {
                        self.visit(lets, node, scope, &mut steps, &mut values);
                        continue;
                    }
                    None
                }
                IntervalStep::TakeTableError => {
                    table_errors.push(self.tables.error.take());
                    continue;
                }
                IntervalStep::RestoreTableError => {
                    if let Some(error) = table_errors.pop().flatten() {
                        self.tables.fail::<()>(error);
                    }
                    continue;
                }
                IntervalStep::Settle {
                    slot,
                    before,
                    failure,
                } => {
                    self.settle(lets, slot, values.pop().flatten(), before, failure);
                    continue;
                }
                IntervalStep::Read(slot) => self
                    .bound(lets, slot)
                    .unwrap_or_else(|error| self.record(Err(error))),
                IntervalStep::EndLet(slot) => {
                    lets.borrow_mut().truncate(slot);
                    values.pop().flatten()
                }
                IntervalStep::Combine(combine) => self.combine(combine, &mut values),
            };
            values.push(value.and_then(bounded_interval));
        }
        values.pop().flatten()
    }

    fn visit<'s>(
        &self,
        lets: &IntervalLets<'s>,
        node: &'s Scalar,
        scope: LetScope,
        steps: &mut Vec<IntervalStep<'s>>,
        values: &mut Vec<Option<Interval>>,
    ) {
        let operand = |steps: &mut Vec<IntervalStep<'s>>, value| {
            steps.extend([
                IntervalStep::RestoreTableError,
                IntervalStep::Visit(value, scope),
                IntervalStep::TakeTableError,
            ]);
        };
        let mut combine = |combine, a, b| {
            steps.push(IntervalStep::Combine(combine));
            operand(steps, b);
            operand(steps, a);
        };
        let value = match node {
            Scalar::Number(q) => Some(Interval::point(q.clone())),
            Scalar::Variable(name) => {
                let Some(slot) = binding_slot(&lets.borrow(), scope, name) else {
                    let value = (self.vars)(name).unwrap_or_else(|error| self.record(Err(error)));
                    values.push(value.and_then(bounded_interval));
                    return;
                };
                let pending = {
                    let lets = lets.borrow();
                    let binding = &lets[slot];
                    binding
                        .state
                        .cached
                        .is_none()
                        .then_some((binding.state.value, binding.outer))
                };
                if let Some((value, outer)) = pending {
                    steps.extend([
                        IntervalStep::Read(slot),
                        IntervalStep::Settle {
                            slot,
                            before: self.uncertainty.get(),
                            failure: self.failure.take(),
                        },
                        IntervalStep::Visit(value, outer),
                    ]);
                    return;
                }
                self.bound(lets, slot)
                    .unwrap_or_else(|error| self.record(Err(error)))
            }
            Scalar::Sum(a, b) => return combine(Combine::Binary(Interval::add), a, b),
            Scalar::Difference(a, b) => return combine(Combine::Binary(Interval::sub), a, b),
            Scalar::Product(a, b) => return combine(Combine::Binary(Interval::mul), a, b),
            Scalar::Quotient(a, b) => return combine(Combine::Quotient, a, b),
            Scalar::Power(a, b) => return combine(Combine::Power, a, b),
            Scalar::Call(Function::CheckDomain, args) => {
                if let Some((body, checks)) = args.split_last() {
                    steps.push(IntervalStep::Combine(Combine::CheckDomain(checks.len())));
                    operand(steps, body);
                    for check in checks.iter().rev() {
                        operand(steps, check);
                    }
                    return;
                }
                None
            }
            Scalar::Call(Function::Let(name), args) => {
                if let [value, body] = args.as_slice() {
                    let mut lets = lets.borrow_mut();
                    let slot = lets.len();
                    lets.push(Binding {
                        name,
                        outer: scope,
                        state: Thunk {
                            value,
                            cached: None,
                        },
                    });
                    steps.extend([
                        IntervalStep::EndLet(slot),
                        IntervalStep::Visit(body, Some(slot)),
                    ]);
                    return;
                }
                None
            }
            Scalar::Call(Function::Choice, args) => {
                values.push(self.scoped(lets, scope, |at| at.choice(args)));
                return;
            }
            Scalar::Integral {
                variable,
                lo,
                hi,
                body,
            } => {
                values.push(self.scoped(lets, scope, |at| at.integral(variable, lo, hi, body)));
                return;
            }
            Scalar::Call(Function::Lookup(name), args) => {
                self.scoped(lets, scope, |at| at.lookup(name, args))
            }
            Scalar::Call(Function::RowIndex(name), args) => {
                self.scoped(lets, scope, |at| at.row_index(name, args))
            }
            Scalar::Call(Function::IntegerFold(symbol, product), args) => {
                self.scoped(lets, scope, |at| at.integer_fold(symbol, *product, args))
            }
            Scalar::Call(Function::TableError(error), _) => self.tables.fail(error.clone()),
            Scalar::Call(Function::Root(variable), args) => {
                self.scoped(lets, scope, |at| at.root(variable, args))
            }
            Scalar::Call(Function::Invalid(err), _) => self.record(Err(*err)),
            Scalar::Call(Function::Index, args) => self.scoped(lets, scope, |at| at.index(args)),
            Scalar::Call(Function::Interp(grid), args) => {
                self.scoped(lets, scope, |at| at.interpolate(grid, args))
            }
            Scalar::Call(f, args) => {
                steps.push(IntervalStep::Combine(Combine::Call(f, args)));
                for arg in args.iter().rev() {
                    operand(steps, arg);
                }
                return;
            }
            Scalar::Unsupported => None,
        };
        values.push(value.and_then(bounded_interval));
    }

    #[cfg_attr(debug_assertions, inline(never))]
    fn combine(
        &self,
        combine: Combine<'_>,
        values: &mut Vec<Option<Interval>>,
    ) -> Option<Interval> {
        let count = match combine {
            Combine::CheckDomain(checks) => checks + 1,
            Combine::Call(_, args) => args.len(),
            Combine::Binary(_) | Combine::Quotient | Combine::Power => 2,
        };
        let mut operands = values.split_off(values.len().checked_sub(count)?);
        match combine {
            Combine::Binary(op) => Some(op(operands[0].as_ref()?, operands[1].as_ref()?)),
            Combine::Quotient => {
                let denominator = operands.pop()??;
                if denominator.is_zero()
                    && self.tables.arithmetic != ArithmeticScope::PowerDomainsOnly
                {
                    return self.record(Err(Failure::Domain("division by zero")));
                }
                operands.pop()??.div(&denominator)
            }
            Combine::Power => {
                let power = operands.pop()??;
                self.power(operands.pop()??, power)
            }
            Combine::CheckDomain(_) => {
                let value = operands.pop()?;
                value.filter(|_| operands.iter().all(Option::is_some))
            }
            Combine::Call(f, args) => {
                self.call(f, args, operands.into_iter().collect::<Option<_>>()?)
            }
        }
    }

    /// Evaluates a callback-driven operation in `scope`, reading its bindings through `read`.
    fn scoped<'s, T>(
        &self,
        lets: &IntervalLets<'s>,
        scope: LetScope,
        f: impl FnOnce(&IntervalEvaluation<'_>) -> T,
    ) -> T {
        if scope.is_none() {
            return f(self);
        }
        f(&self.with_vars(&|name| self.read(lets, scope, name)))
    }

    fn read<'s>(
        &self,
        lets: &IntervalLets<'s>,
        scope: LetScope,
        name: &str,
    ) -> Result<Option<Interval>, Failure> {
        let Some(slot) = binding_slot(&lets.borrow(), scope, name) else {
            return (self.vars)(name);
        };
        let pending = {
            let lets = lets.borrow();
            let binding = &lets[slot];
            binding
                .state
                .cached
                .is_none()
                .then_some((binding.state.value, binding.outer))
        };
        if let Some((value, outer)) = pending {
            let before = self.uncertainty.get();
            let failure = self.failure.take();
            let value = self.run(lets, value, outer);
            self.settle(lets, slot, value, before, failure);
        }
        self.bound(lets, slot)
    }

    /// Caches a `let` value with its own failure, restoring the reader's failure.
    fn settle(
        &self,
        lets: &IntervalLets<'_>,
        slot: usize,
        value: Option<Interval>,
        before: u64,
        failure: Option<Failure>,
    ) {
        let failure = self.failure.replace(failure);
        lets.borrow_mut()[slot].state.cached = Some((
            failure.map_or(Ok(value), Err),
            self.uncertainty.get() != before,
        ));
    }

    /// Each read of an uncertain `let` value counts as one more uncertain step.
    fn bound(&self, lets: &IntervalLets<'_>, slot: usize) -> Result<Option<Interval>, Failure> {
        let (value, uncertain) = lets.borrow()[slot]
            .state
            .cached
            .clone()
            .unwrap_or((Ok(None), false));
        if uncertain {
            self.uncertainty.set(self.uncertainty.get() + 1);
        }
        value
    }

    #[cfg_attr(debug_assertions, inline(never))]
    fn lookup(&self, name: &str, args: &[Scalar]) -> Option<Interval> {
        let index = self.tables.matching_row(name, args, |test| {
            let truth = self.evaluate(test)?;
            truth.is_point().then(|| !truth.is_zero())
        })?;
        self.evaluate(&args[2 * index + 1])
    }

    #[cfg_attr(debug_assertions, inline(never))]
    fn row_index(&self, name: &str, args: &[Scalar]) -> Option<Interval> {
        let (index, cells) = args.split_first()?;
        let index = self.evaluate(index)?;
        let index = self.tables.record(row_index(
            name,
            index.is_point().then_some(&index.lo),
            cells.len(),
        ))?;
        self.evaluate(&cells[index])
    }

    #[cfg_attr(debug_assertions, inline(never))]
    fn index(&self, args: &[Scalar]) -> Option<Interval> {
        let (index, items) = args.split_first()?;
        let values = self.values(items);
        let index = self.evaluate(index)?;
        let i = match structured::index(&index, items.len()) {
            Ok(i) => i,
            Err(err) => return self.record(Err(err)),
        };
        Some(values?.swap_remove(i))
    }

    #[cfg_attr(debug_assertions, inline(never))]
    fn power(&self, base: Interval, power: Interval) -> Option<Interval> {
        if let Err(error) = structured::power_domain(&base, &power) {
            return self.record(Err(error));
        }
        if power.is_point()
            && let Some(d @ (1 | 2)) = power.lo.denom().to_i64()
        {
            let n = power.lo.numer().to_i64()?;
            power_fits(interval_bits(&base), n.unsigned_abs()).then(|| base.pow_rat(n, d))?
        } else {
            base.pow_interval(&power)
        }
    }

    #[cfg_attr(debug_assertions, inline(never))]
    fn choice(&self, args: &[Scalar]) -> Option<Interval> {
        let [g, a, b] = args else {
            return None;
        };
        let before = self.uncertainty.get();
        let t = self.evaluate(g)?;
        if t.is_point() {
            return self.evaluate(if t.is_zero() { b } else { a });
        }
        let narrow = self.uncertainty.get() == before;
        let arm = |e: &Scalar, yes| {
            let failure = Cell::new(None);
            let value = if narrow
                && let Some((n, panel)) =
                    g.restrict_branch(&|name| (self.vars)(name).ok().flatten(), yes)
            {
                IntervalEvaluation {
                    failure: &failure,
                    ..*self
                }
                .with_vars(&|key| {
                    if key == n {
                        Ok(Some(panel.clone()))
                    } else {
                        (self.vars)(key)
                    }
                })
                .evaluate(e)
            } else {
                IntervalEvaluation {
                    failure: &failure,
                    ..*self
                }
                .evaluate(e)
            };
            failure.get().map_or(Ok(value), Err)
        };
        let left = arm(a, true);
        let left_table = self.tables.error.take();
        let right = arm(b, false);
        let right_table = self.tables.error.take();
        if left_table.is_some() || right_table.is_some() {
            let definite = |issue: Option<&TableError>,
                            value: &Result<Option<Interval>, Failure>| {
                matches!(issue, Some(TableError::Domain(_)))
                    || matches!(value, Err(Failure::Domain(_)))
            };
            let both_invalid =
                definite(left_table.as_ref(), &left) && definite(right_table.as_ref(), &right);
            let issue = left_table.or(right_table)?;
            return self.tables.fail(if both_invalid {
                TableError::Domain(issue.detail())
            } else {
                TableError::Indeterminate(format!(
                    "cannot certify table access in an undecided conditional branch: {}",
                    issue.detail()
                ))
            });
        }
        match (left, right) {
            (Ok(a), Ok(b)) => bounded_interval(a?.hull(&b?)),
            (Err(error @ Failure::Domain(_)), Err(Failure::Domain(_))) => self.record(Err(error)),
            (Err(Failure::Domain(detail)), _) | (_, Err(Failure::Domain(detail))) => {
                self.record(Err(Failure::Unresolved(detail)))
            }
            (Err(error), _) | (_, Err(error)) => self.record(Err(error)),
        }
    }

    #[cfg_attr(debug_assertions, inline(never))]
    fn integer_fold(&self, symbol: &str, product: bool, args: &[Scalar]) -> Option<Interval> {
        let [lo, hi, body] = args else {
            return None;
        };
        let (lo, hi) = self.operands(lo, hi)?;
        let (lo, count) = self.tables.record(integer_range(
            lo.is_point().then_some(&lo.lo),
            hi.is_point().then_some(&hi.lo),
        ))?;
        self.tables.spend(count)?;
        let mut total = Interval::from_int(i128::from(product));
        for i in 0..count {
            let index = Interval::point(&lo + q_int(i as i128));
            let value = self
                .with_vars(&|name| {
                    if name == symbol {
                        Ok(Some(index.clone()))
                    } else {
                        (self.vars)(name)
                    }
                })
                .evaluate(body)?;
            total = if product {
                total.mul(&value)
            } else {
                total.add(&value)
            };
            if interval_bits(&total) > MAX_RATIONAL_BITS {
                return None;
            }
        }
        Some(total)
    }

    #[cfg_attr(debug_assertions, inline(never))]
    fn root(&self, variable: &str, args: &[Scalar]) -> Option<Interval> {
        let [lo, hi, body] = args else {
            return None;
        };
        let (lo, hi) = self.operands(lo, hi)?;
        if body.moves_integral_limit(variable) {
            return self.record(Err(Failure::Unsupported(crate::num::LEIBNIZ_MOVING_LIMIT)));
        }
        let residual = |x: Interval, failure: &Cell<Option<Failure>>| {
            IntervalEvaluation { failure, ..*self }
                .with_vars(&|n| {
                    if n == variable {
                        Ok(Some(x.clone()))
                    } else {
                        (self.vars)(n)
                    }
                })
                .evaluate(body)
        };
        if lo.hi < hi.lo {
            let whole = Cell::new(None);
            residual(Interval::new(lo.lo.clone(), hi.hi.clone()), &whole);
            if let Some(error @ Failure::Domain(_)) = whole.get() {
                return self.record(Err(error));
            }
        }
        let samples = Cell::new(None);
        let root = crate::num::certified_root(
            &lo,
            &hi,
            |x| residual(x, &samples),
            |x| {
                let x = Jet6::var(x);
                let jet = body.jet_in(
                    &|n| {
                        if n == variable {
                            Some(x.clone())
                        } else {
                            Some(Jet6::constant((self.vars)(n).ok()??))
                        }
                    },
                    true,
                )?;
                Some(crate::num::RootSlope {
                    first: jet.c[1].clone(),
                    second: None,
                })
            },
        );
        match root {
            Ok(root) => Some(root),
            Err(crate::num::RootFailure::WorkLimit) => {
                self.record(Err(Failure::WorkLimit(crate::num::ROOT_WORK_LIMIT_DETAIL)))
            }
            Err(_) => {
                // Slope certification can fail before the first residual sample.
                if samples.get().is_none() {
                    residual(lo.clone(), &samples);
                    residual(hi.clone(), &samples);
                }
                match samples.get() {
                    Some(error @ Failure::Domain(_)) => self.record(Err(error)),
                    _ => None,
                }
            }
        }
    }

    #[cfg_attr(debug_assertions, inline(never))]
    fn interpolate(&self, grid: &Result<Rc<Grid>, Failure>, args: &[Scalar]) -> Option<Interval> {
        let (x, rest) = args.split_first()?;
        let normalize = |e: &Scalar| {
            let range = self.evaluate(e)?;
            Some(e.exact().map_or(range, Interval::point))
        };
        let x = normalize(x);
        let bound = match rest {
            [] => None,
            [e] => Some(normalize(e)),
            _ => return None,
        };
        let bound_check = structured::check_bound(bound.as_ref().and_then(Option::as_ref));
        let query_check = match (grid, &x) {
            (Ok(grid), Some(x)) => grid.check_query(x),
            (Ok(_), None) => Ok(()),
            (Err(error), _) => Err(*error),
        };
        for check in [query_check, bound_check] {
            if let Err(error) = check {
                self.record(Err(error));
            }
        }
        let grid = grid.as_ref().ok()?;
        let bound = match bound {
            Some(bound) => Some(bound?),
            None => None,
        };
        let enclosure = self.record(grid.enclose(&x?, bound.as_ref()))?;
        if (grid.is_monotone() && !enclosure.is_point())
            || bound.is_some_and(|bound| bound.hi.is_positive())
        {
            self.uncertainty.set(self.uncertainty.get() + 1);
        }
        Some(enclosure)
    }

    #[cfg_attr(debug_assertions, inline(never))]
    fn call(&self, f: &Function, args: &[Scalar], values: Vec<Interval>) -> Option<Interval> {
        if self.tables.arithmetic == ArithmeticScope::GuardedArguments {
            match (f, values.as_slice()) {
                (Function::Ln | Function::Log10, [x]) => self
                    .tables
                    .require_domain(!x.hi.is_positive(), "logarithm of a nonpositive value")?,
                (Function::Elementary(Elementary::Asin | Elementary::Acos), [x]) => {
                    self.tables.require_domain(
                        x.hi < q_int(-1) || x.lo > q_one(),
                        "inverse trigonometric argument is outside [-1, 1]",
                    )?
                }
                (Function::Mod, [_, divisor]) => self
                    .tables
                    .require_domain(divisor.is_zero(), "modulo by zero")?,
                _ => {}
            }
        }
        match (f, values.as_slice()) {
            (Function::Sqrt, [x]) if x.hi.is_negative() => self.record(Err(Failure::Domain(
                "square root requires a nonnegative argument",
            ))),
            (Function::Ln | Function::Log10, [x])
                if !x.hi.is_positive()
                    && self.tables.arithmetic != ArithmeticScope::PowerDomainsOnly =>
            {
                self.record(Err(Failure::Domain(
                    "logarithm requires a positive argument",
                )))
            }
            (Function::Compare(op), [a, b])
                if a.compare(*op, b).is_none()
                    && let [lhs, rhs] = args
                    && lhs.is_guard_polynomial()
                    && rhs.is_guard_polynomial()
                    && let Some(q) = Ratio::difference(lhs, rhs)
                        .and_then(Ratio::into_poly)
                        .and_then(|poly| poly.scalar()) =>
            {
                Some(Interval::from_int(i128::from(exact_comparison(
                    &q,
                    *op,
                    &q_zero(),
                ))))
            }
            _ => interval_call(f, &values),
        }
    }

    #[cfg_attr(debug_assertions, inline(never))]
    fn integral(
        &self,
        variable: &str,
        lo: &Scalar,
        hi: &Scalar,
        body: &Scalar,
    ) -> Option<Interval> {
        let (lower, upper) = self.operands(lo, hi)?;
        let (a, b, moving) = if let Some((a, b)) = lo.exact().zip(hi.exact()) {
            if let Some(value) = integrate_poly(body, variable, &a, &b) {
                return Some(Interval::point(value));
            }
            (a, b, None)
        } else {
            let span = upper.sub(&lower);
            if span.is_zero() {
                return Some(span);
            }
            (q_zero(), q_one(), Some(span))
        };
        let mut hoisted: BTreeMap<String, Interval> = BTreeMap::new();
        let mut bound: BTreeSet<String> = BTreeSet::from([variable.to_owned()]);
        let (hoisted_body, _) = hoist_integral_invariants(
            body,
            &mut bound,
            &mut hoisted,
            self.vars,
            self.uncertainty,
            self.tables,
        );
        let body = &hoisted_body;
        let total = match quadrature(
            &a,
            &b,
            8,
            &QuadTolerance::standard(),
            &|t| {
                let x = if moving.is_some() {
                    lower.interpolate(&upper, &t)
                } else {
                    t
                };
                self.with_vars(&|n| {
                    if n == variable {
                        Ok(Some(x.clone()))
                    } else if let Some(iv) = hoisted.get(n) {
                        Ok(Some(iv.clone()))
                    } else {
                        (self.vars)(n)
                    }
                })
                .evaluate(body)
            },
            &|jet| {
                let jet = if let Some(span) = &moving {
                    let mut x = Jet6::constant(lower.interpolate(&upper, &jet.c[0]));
                    x.c[1] = span.clone();
                    x
                } else {
                    jet
                };
                body.jet_with(&|n| {
                    if n == variable {
                        Some(jet.clone())
                    } else if let Some(iv) = hoisted.get(n) {
                        Some(Jet6::constant(iv.clone()))
                    } else {
                        Some(Jet6::constant((self.vars)(n).ok()??))
                    }
                })
            },
        ) {
            Ok(total) => total,
            Err(crate::num::QuadratureFailure::InconsistentEnclosure) => {
                return self.record(Err(Failure::Domain(
                    crate::num::QuadratureFailure::INCONSISTENT_DETAIL,
                )));
            }
            Err(crate::num::QuadratureFailure::Undefined) => return None,
        };
        bounded_interval(moving.map_or_else(|| total.clone(), |span| total.mul(&span)))
    }
}

fn bounded_interval(value: Interval) -> Option<Interval> {
    (interval_bits(&value) <= MAX_RATIONAL_BITS).then_some(value)
}

fn exact_add(a: (Q, i32), b: (Q, i32), add: bool) -> Option<(Q, i32)> {
    let b = if add { b } else { (-b.0, b.1) };
    if a.0.is_zero() {
        Some(b)
    } else if b.0.is_zero() || a.1 == b.1 {
        Some((a.0 + b.0, a.1))
    } else {
        None
    }
}

fn exact_call(f: &Function, args: &[&Q]) -> Option<Q> {
    match (f, args) {
        (Function::Len, args) => Some(q_int(args.len() as i128)),
        (Function::Interp(Ok(grid)), [x, rest @ ..]) => {
            let bound = rest.first().map(|e| Interval::point((*e).clone()));
            let enclosure = grid
                .enclose(&Interval::point((*x).clone()), bound.as_ref())
                .ok()?;
            enclosure.is_point().then_some(enclosure.lo)
        }
        (Function::Compare(op), [a, b]) => Some(q_int(i128::from(exact_comparison(a, *op, b)))),
        (Function::And, [a, b]) => Some((*a).min(*b).clone()),
        (Function::Or, [a, b]) => Some((*a).max(*b).clone()),
        (Function::Not, [a]) => Some(q_one() - *a),
        (Function::Sqrt, [a]) => exact_sqrt(a),
        (Function::Abs, [a]) => Some(a.abs()),
        (Function::Min, [a, b]) => Some((*a).min(*b).clone()),
        (Function::Max, [a, b]) => Some((*a).max(*b).clone()),
        (Function::Mod, [a, b]) => q_mod(a, b),
        (Function::Exp, [a]) if a.is_zero() => Some(q_one()),
        (Function::Ln | Function::Log10, [a]) if a.is_one() => Some(q_zero()),
        _ => None,
    }
}

fn interval_call(f: &Function, args: &[Interval]) -> Option<Interval> {
    if args.iter().all(Interval::is_point)
        && let Some(value) = exact_call(f, &args.iter().map(|a| &a.lo).collect::<Vec<_>>())
    {
        return Some(Interval::point(value));
    }
    match (f, args) {
        (Function::Len, args) => Some(Interval::from_int(args.len() as i128)),
        (Function::Compare(op), [a, b]) => Some(match a.compare(*op, b) {
            Some(t) => Interval::from_int(i128::from(t)),
            None => Interval::new(q_zero(), q_one()),
        }),
        (Function::And, [a, b]) => Some(a.min(b)),
        (Function::Or, [a, b]) => Some(a.max(b)),
        (Function::Not, [a]) => Some(Interval::from_int(1).sub(a)),
        (Function::Elementary(op), [a]) => op.interval(a),
        (Function::Sqrt, [a]) => a.sqrt(),
        (Function::Abs, [a]) => Some(a.abs()),
        (Function::Min, [a, b]) => Some(a.min(b)),
        (Function::Max, [a, b]) => Some(a.max(b)),
        (Function::Exp, [a]) => a.try_exp(),
        (Function::Ln, [a]) => a.ln(),
        (Function::Log10, [a]) => a.log10(),
        (Function::Pi, []) => Some(Interval::pi()),
        (Function::UnitPi, []) => Some(Interval::pi()),
        _ => None,
    }
}

#[doc(hidden)]
pub type Monomial = BTreeMap<Scalar, u32>;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[doc(hidden)]
pub struct Poly(pub BTreeMap<Monomial, Q>);

impl Poly {
    #[doc(hidden)]
    pub fn constant(coefficient: Q) -> Self {
        Self::term(Monomial::new(), coefficient)
    }

    #[doc(hidden)]
    pub fn atom(atom: Scalar) -> Self {
        Self::term(BTreeMap::from([(atom, 1)]), q_one())
    }

    fn term(monomial: Monomial, coefficient: Q) -> Self {
        let mut poly = Self::default();
        poly.insert(monomial, coefficient);
        poly
    }

    fn insert(&mut self, monomial: Monomial, coefficient: Q) -> u64 {
        use std::collections::btree_map::Entry;
        match self.0.entry(monomial) {
            Entry::Occupied(mut entry) => {
                *entry.get_mut() += coefficient;
                let bits = rational_bits(entry.get());
                if entry.get().is_zero() {
                    entry.remove();
                }
                bits
            }
            Entry::Vacant(entry) if !coefficient.is_zero() => {
                rational_bits(entry.insert(coefficient))
            }
            _ => 0,
        }
    }

    fn scalar(&self) -> Option<Q> {
        match self.0.len() {
            0 => Some(q_zero()),
            1 => self.0.get(&Monomial::new()).cloned(),
            _ => None,
        }
    }

    fn is_zero(&self) -> bool {
        self.0.is_empty()
    }

    fn is_one(&self) -> bool {
        self.0.len() == 1 && self.0.get(&Monomial::new()).is_some_and(One::is_one)
    }

    fn coefficient_product(a: &Q, b: &Q) -> Q {
        if a.is_one() {
            b.clone()
        } else if b.is_one() {
            a.clone()
        } else {
            a * b
        }
    }

    fn scale(&self, factor: Q) -> Self {
        if factor.is_zero() {
            return Self::default();
        }
        Self(
            self.0
                .iter()
                .map(|(m, c)| (m.clone(), Self::coefficient_product(c, &factor)))
                .collect(),
        )
    }

    fn add(mut self, other: Self) -> Option<Self> {
        for (monomial, coefficient) in other.0 {
            let bits = self.insert(monomial, coefficient);
            if self.0.len() > MAX_POLY_TERMS || bits > MAX_RATIONAL_BITS {
                return None;
            }
        }
        Some(self)
    }

    fn mul(&self, other: &Self) -> Option<Self> {
        if let Some(product) = self
            .is_one()
            .then_some(other)
            .or_else(|| other.is_one().then_some(self))
        {
            return (product.0.len() <= MAX_POLY_TERMS
                && product
                    .0
                    .values()
                    .all(|q| rational_bits(q) <= MAX_RATIONAL_BITS))
            .then(|| product.clone());
        }
        if self.0.len() * other.0.len() > MAX_POLY_TERMS * 16 {
            return None;
        }
        let mut product = Self::default();
        for (left, a) in &self.0 {
            for (right, b) in &other.0 {
                let mut monomial = left.clone();
                let mut radicals = Vec::new();
                for (atom, degree) in right {
                    let count = monomial.entry(atom.clone()).or_default();
                    *count = count.checked_add(*degree)?;
                    if *count >= 2
                        && let Scalar::Call(Function::Sqrt, args) = atom
                        && let [radicand] = args.as_slice()
                        && radicand.number().is_some_and(|q| !q.is_negative())
                        && let Some(poly) = Ratio::of(radicand)?.into_poly()
                    {
                        radicals.push(poly.pow(*count / 2)?);
                        *count %= 2;
                    }
                }
                monomial.retain(|_, degree| *degree != 0);
                let mut term = Self::term(monomial, Self::coefficient_product(a, b));
                for radical in radicals {
                    term = term.mul(&radical)?;
                }
                product = product.add(term)?;
            }
        }
        Some(product)
    }

    #[doc(hidden)]
    pub fn pow(&self, mut power: u32) -> Option<Self> {
        if power > MAX_POWER {
            return None;
        }
        let mut result = Self::constant(q_one());
        let mut base = self.clone();
        while power != 0 {
            if power & 1 == 1 {
                result = result.mul(&base)?;
            }
            power >>= 1;
            if power != 0 {
                base = base.mul(&base)?;
            }
        }
        Some(result)
    }

    fn common_factor(&self) -> Monomial {
        let Some((first, _)) = self.0.first_key_value() else {
            return Monomial::new();
        };
        let mut common = first.clone();
        for term in self.0.keys() {
            common.retain(|atom, count| {
                *count = (*count).min(term.get(atom).copied().unwrap_or(0));
                *count != 0
            });
        }
        common
    }

    fn divide_monomial(self, divisor: &Monomial) -> Self {
        if divisor.is_empty() {
            return self;
        }
        Self(
            self.0
                .into_iter()
                .map(|(mut monomial, c)| {
                    for (atom, count) in divisor {
                        *monomial.get_mut(atom).expect("common monomial") -= count;
                    }
                    monomial.retain(|_, count| *count != 0);
                    (monomial, c)
                })
                .collect(),
        )
    }

    fn expression(&self) -> Scalar {
        let terms = self
            .0
            .iter()
            .map(|(monomial, coefficient)| {
                let factors = monomial
                    .iter()
                    .map(|(atom, degree)| {
                        if *degree == 1 {
                            atom.clone()
                        } else {
                            Scalar::binary(
                                BinOp::Pow,
                                atom.clone(),
                                Scalar::int(i128::from(*degree)),
                            )
                        }
                    })
                    .collect();
                let term = Scalar::balanced(BinOp::Mul, factors);
                match term {
                    None => Scalar::Number(coefficient.clone()),
                    Some(term) if coefficient.is_one() => term,
                    Some(term) => {
                        Scalar::binary(BinOp::Mul, Scalar::Number(coefficient.clone()), term)
                    }
                }
            })
            .collect();
        Scalar::balanced(BinOp::Add, terms).unwrap_or_else(|| Scalar::int(0))
    }

    fn univariate(&self, variable: &str) -> Option<Polynomial> {
        let atom = Scalar::Variable(variable.into());
        let mut result = Vec::new();
        for (monomial, coefficient) in &self.0 {
            let power = match monomial.len() {
                0 => 0,
                1 => usize::try_from(*monomial.get(&atom)?).ok()?,
                _ => return None,
            };
            if power > MAX_POWER as usize {
                return None;
            }
            if power >= result.len() {
                result.resize(power + 1, q_zero());
            }
            result[power] = coefficient.clone();
        }
        Some(Polynomial(result))
    }
}

/// Normalized arguments of opaque calls, so a call that recurs is normalized once.
pub(crate) type CallArguments = BTreeMap<Scalar, Option<Scalar>>;

#[derive(Clone)]
#[doc(hidden)]
pub struct Ratio {
    num: Poly,
    den: Poly,
}

impl Ratio {
    fn new(num: Poly, den: Poly) -> Option<Self> {
        if den.is_one() {
            return Some(Self::polynomial(num));
        }
        let leading = den.0.first_key_value()?.1.recip();
        let mut common = num.common_factor();
        let den_factor = den.common_factor();
        common.retain(|atom, count| {
            *count = (*count).min(den_factor.get(atom).copied().unwrap_or(0));
            *count != 0
        });
        let num = num.divide_monomial(&common).scale(leading.clone());
        let den = den.divide_monomial(&common).scale(leading);
        if num.is_zero() || num == den {
            return Some(Self::polynomial(Poly::constant(if num.is_zero() {
                q_zero()
            } else {
                q_one()
            })));
        }
        Some(Self { num, den })
    }

    fn polynomial(num: Poly) -> Self {
        Self {
            num,
            den: Poly::constant(q_one()),
        }
    }

    #[doc(hidden)]
    pub fn into_poly(self) -> Option<Poly> {
        self.den.is_one().then_some(self.num)
    }

    #[doc(hidden)]
    pub fn expression(&self) -> Scalar {
        if self.den.is_one() {
            self.num.expression()
        } else {
            Scalar::binary(BinOp::Div, self.num.expression(), self.den.expression())
        }
    }

    #[doc(hidden)]
    pub fn of(value: &Scalar) -> Option<Self> {
        Self::normalize(value, false)
    }

    // Deep simplification has already normalized the arguments of opaque calls.
    fn normalize(value: &Scalar, normalized_calls: bool) -> Option<Self> {
        Self::normalize_with(value, normalized_calls, &mut CallArguments::new())
    }

    pub(crate) fn normalize_with(
        value: &Scalar,
        normalized_calls: bool,
        arguments: &mut CallArguments,
    ) -> Option<Self> {
        let mut normalize = |s| Self::normalize_with(s, normalized_calls, arguments);
        Some(match value {
            Scalar::Number(q) => Self::polynomial(Poly::constant(q.clone())),
            Scalar::Sum(a, b) | Scalar::Difference(a, b) => {
                return normalize(a)?.sum(normalize(b)?, matches!(value, Scalar::Difference(..)));
            }
            Scalar::Product(a, b) => {
                return normalize(a)?.product(normalize(b)?, false);
            }
            Scalar::Quotient(a, b) => {
                return normalize(a)?.product(normalize(b)?, true);
            }
            Scalar::Power(base, exp) => {
                let exp = normalize(exp)?;
                if exp.den.is_one()
                    && let Some(q) = exp.num.scalar()
                    && q.is_integer()
                {
                    return Self::power(base, integer(&q)?, normalized_calls, arguments);
                }
                Self::atom(Scalar::binary(
                    BinOp::Pow,
                    normalize(base)?.expression(),
                    exp.expression(),
                ))
            }
            // Independent ranges cannot be identified as one algebraic atom.
            value if value.uncertain_interpolation() => return None,
            Scalar::Call(Function::Interp(Ok(grid)), _) if grid.is_monotone() => {
                Self::polynomial(Poly::constant(value.exact()?))
            }
            Scalar::Call(f @ Function::Interp(_), args)
                if let [x, bound] = args.as_slice()
                    && bound.exact().is_some_and(|q| q.is_zero()) =>
            {
                normalize(&Scalar::call(f.clone(), vec![x.clone()]))?
            }
            Scalar::Call(..) if normalized_calls => Self::atom(value.clone()),
            Scalar::Call(f, args) => {
                let args = args
                    .iter()
                    .map(|arg| {
                        if let Some(done) = arguments.get(arg) {
                            return done.clone();
                        }
                        let done =
                            Self::normalize_with(arg, false, arguments).map(|r| r.expression());
                        arguments.insert(arg.clone(), done.clone());
                        done
                    })
                    .collect::<Option<_>>()?;
                Self::atom(Scalar::call(f.clone(), args))
            }
            Scalar::Integral { .. } => {
                let mut uncertain = false;
                value.visit_while(&mut |part| {
                    uncertain |= part.uncertain_interpolation();
                    !uncertain
                });
                if uncertain {
                    return None;
                }
                Self::atom(value.clone())
            }
            Scalar::Unsupported => return None,
            value => Self::atom(value.clone()),
        })
    }

    fn sum(self, mut rhs: Self, subtract: bool) -> Option<Self> {
        if subtract {
            rhs.num = rhs.num.scale(q_int(-1));
        }
        if self.den == rhs.den {
            return Self::new(self.num.add(rhs.num)?, self.den);
        }
        let num = self.num.mul(&rhs.den)?.add(rhs.num.mul(&self.den)?)?;
        Self::new(num, self.den.mul(&rhs.den)?)
    }

    fn product(self, rhs: Self, divide: bool) -> Option<Self> {
        let (num, den) = if divide {
            (rhs.den, rhs.num)
        } else {
            (rhs.num, rhs.den)
        };
        Self::new(self.num.mul(&num)?, self.den.mul(&den)?)
    }

    fn power(
        base: &Scalar,
        n: i32,
        normalized_calls: bool,
        arguments: &mut CallArguments,
    ) -> Option<Self> {
        if n.unsigned_abs() > MAX_POWER {
            return None;
        }
        if let Scalar::Call(Function::Sqrt, args) = base
            && let [radicand] = args.as_slice()
            && radicand
                .number()
                .is_some_and(|q| q.is_positive() || (q.is_zero() && n >= 0))
            && n % 2 == 0
        {
            return Self::power(radicand, n / 2, normalized_calls, arguments);
        }
        if let Scalar::Product(a, b) | Scalar::Quotient(a, b) = base {
            let (a, b) = (
                Self::power(a, n, normalized_calls, arguments)?,
                Self::power(b, n, normalized_calls, arguments)?,
            );
            return if matches!(base, Scalar::Product(..)) {
                Self::new(a.num.mul(&b.num)?, a.den.mul(&b.den)?)
            } else {
                Self::new(a.num.mul(&b.den)?, a.den.mul(&b.num)?)
            };
        }
        let base = Self::normalize_with(base, normalized_calls, arguments)?;
        let (num, den) = if n < 0 {
            (base.den, base.num)
        } else {
            (base.num, base.den)
        };
        Self::new(num.pow(n.unsigned_abs())?, den.pow(n.unsigned_abs())?)
    }

    fn atom(value: Scalar) -> Self {
        Self::polynomial(match value {
            Scalar::Number(q) => Poly::constant(q),
            atom => Poly::atom(atom),
        })
    }

    fn difference(a: &Scalar, b: &Scalar) -> Option<Self> {
        let mut radicands = BTreeSet::new();
        let mut collect = |value: &Scalar| {
            if let Scalar::Call(Function::Sqrt, args) = value
                && let [Scalar::Number(d)] = args.as_slice()
                && d.is_positive()
            {
                radicands.insert(d.clone());
            }
        };
        a.visit(&mut collect);
        b.visit(&mut collect);
        let mut representatives = Vec::new();
        let mut replacements = BTreeMap::new();
        for d in radicands {
            if let Some((base, factor)) = representatives
                .iter()
                .find_map(|base| Some((base, exact_sqrt(&(&d / base))?)))
            {
                let root = |d| Scalar::call(Function::Sqrt, vec![Scalar::Number(d)]);
                replacements.insert(
                    root(d),
                    Scalar::binary(BinOp::Mul, Scalar::Number(factor), root(Q::clone(base))),
                );
            } else {
                representatives.push(d);
            }
        }
        // The pi of a unit scale is the same number as an explicit `pi`.
        replacements.insert(
            Scalar::Call(Function::UnitPi, Vec::new()),
            Scalar::Call(Function::Pi, Vec::new()),
        );
        let difference = Scalar::binary(BinOp::Sub, a.clone(), b.clone());
        Self::of(&rewrite(&difference, &|value| {
            replacements.get(value).cloned()
        }))
    }
}

fn integrate_poly(body: &Scalar, variable: &str, lo: &Q, hi: &Q) -> Option<Q> {
    let poly = Ratio::of(body)?.into_poly()?.univariate(variable)?;
    let range = Range {
        lo: Some(lo.min(hi).clone()),
        hi: Some(lo.max(hi).clone()),
        lo_closed: true,
        hi_closed: true,
    };
    let bound = BoundVariable {
        kind: QuantifierKind::Forall,
        name: variable.into(),
        symbol: variable.into(),
        range,
    };
    if !defined_on(body, &[bound]) {
        return None;
    }
    poly.0
        .iter()
        .enumerate()
        .try_fold(q_zero(), |sum, (power, coefficient)| {
            let exp = i32::try_from(power).ok()?.checked_add(1)?;
            Some(
                sum + coefficient * (q_pow_i32(hi, exp)? - q_pow_i32(lo, exp)?)
                    / q_int(i128::from(exp)),
            )
        })
}

#[derive(Clone)]
struct Range {
    lo: Option<Q>,
    hi: Option<Q>,
    lo_closed: bool,
    hi_closed: bool,
}

impl Range {
    fn from_domain<'a>(expand: &Expand<'a>, scope: &Scope<'a>, domain: &Domain) -> Option<Self> {
        let Domain::Interval {
            lo,
            hi,
            lo_closed,
            hi_closed,
        } = domain
        else {
            return None;
        };
        // Quantifier probes require exact endpoints in canonical units. In particular,
        // a nonzero radian endpoint cannot be replaced by a rational approximation.
        let lo = if matches!(&lo.kind, ExprKind::Unary { op: UnOp::Neg, operand } if is_inf(operand))
        {
            None
        } else {
            Some(expand.scalar(lo, scope)?.exact()?)
        };
        let hi = if is_inf(hi) {
            None
        } else {
            Some(expand.scalar(hi, scope)?.exact()?)
        };
        Some(Self {
            lo,
            hi,
            lo_closed: *lo_closed,
            hi_closed: *hi_closed,
        })
    }

    fn contains(&self, value: &Q) -> bool {
        self.lo
            .as_ref()
            .is_none_or(|lo| value > lo || (value == lo && self.lo_closed))
            && self
                .hi
                .as_ref()
                .is_none_or(|hi| value < hi || (value == hi && self.hi_closed))
    }

    fn is_empty(&self) -> bool {
        self.lo
            .as_ref()
            .zip(self.hi.as_ref())
            .is_some_and(|(lo, hi)| lo > hi || (lo == hi && !(self.lo_closed && self.hi_closed)))
    }

    fn probes(&self) -> Vec<Q> {
        let mut points = Vec::new();
        if let (Some(lo), Some(hi)) = (&self.lo, &self.hi) {
            for fraction in [
                q_one(),
                q_rat(1, 2),
                q_rat(1, 4),
                q_rat(1, 10),
                q_rat(1, 100),
                q_zero(),
            ] {
                points.push(lo + (hi - lo) * fraction);
            }
        } else if let Some(lo) = &self.lo {
            points.extend([0, 1, 2, 3, 10].into_iter().map(|i| lo + q_int(i)));
        } else if let Some(hi) = &self.hi {
            points.extend([0, 1, 2, 3, 10].into_iter().map(|i| hi - q_int(i)));
        } else {
            points.extend([0, 1, -1, 2, -2].into_iter().map(q_int));
        }
        points.retain(|q| self.contains(q));
        points.dedup();
        points
    }

    fn interval(&self) -> Option<Interval> {
        let (lo, hi) = (self.lo.as_ref()?, self.hi.as_ref()?);
        (lo <= hi).then(|| Interval::new(lo.clone(), hi.clone()))
    }
}

fn is_inf(expr: &Expr) -> bool {
    matches!(&expr.kind, ExprKind::Name(path) if path.builtin_ref() == Some("inf"))
}

#[derive(Clone)]
#[doc(hidden)]
pub struct BoundVariable {
    kind: QuantifierKind,
    name: String,
    symbol: String,
    range: Range,
}

impl Scalar {
    pub(crate) fn defined_over(
        &self,
        ranges: impl Iterator<Item = (String, Interval, bool)>,
    ) -> bool {
        let bounds = ranges
            .map(|(symbol, span, closed)| BoundVariable {
                kind: QuantifierKind::Forall,
                name: symbol.clone(),
                symbol,
                range: Range {
                    lo: Some(span.lo),
                    hi: Some(span.hi),
                    lo_closed: closed,
                    hi_closed: closed,
                },
            })
            .collect::<Vec<_>>();
        defined_on(self, &bounds)
    }
}

fn path_shadowed(path: &Path, bound: &BTreeSet<String>) -> bool {
    !path.declaration && matches!(path.segments.as_slice(), [name] if bound.contains(&name.text))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum QuantifierKind {
    Forall,
    Enclosure,
    Exists,
}

#[doc(hidden)]
pub struct Comparison {
    pub first: Scalar,
    pub links: Vec<(CmpOp, Scalar)>,
    pub first_is_mod: bool,
}

impl Comparison {
    fn from_expr<'a>(expand: &Expand<'a>, scope: &Scope<'a>, expr: &Expr) -> Option<Self> {
        let ExprKind::Chain { first, links } = &expr.kind else {
            return None;
        };
        let first_is_mod = matches!(&first.kind, ExprKind::Call { callee, .. } if callee.builtin_ref() == Some("mod"));
        Some(Self {
            first: expand.scalar(first, scope)?,
            links: links
                .iter()
                .map(|(op, rhs)| Some((*op, expand.scalar(rhs, scope)?)))
                .collect::<Option<_>>()?,
            first_is_mod,
        })
    }

    fn structured_issue(&self, vars: &dyn Fn(&str) -> Option<Interval>) -> Option<Failure> {
        let terms = std::iter::once(&self.first).chain(self.links.iter().map(|(_, expr)| expr));
        let mut structured = false;
        for term in terms.clone() {
            term.visit_while(&mut |v| {
                structured |= matches!(
                    v,
                    Scalar::Integral { .. }
                        | Scalar::Call(
                            Function::Interp(_)
                                | Function::Index
                                | Function::Len
                                | Function::CheckDomain
                                | Function::Invalid(_)
                                | Function::Root(_),
                            _
                        )
                );
                !structured
            });
            if structured {
                break;
            }
        }
        if !structured {
            return None;
        }
        let failure = Cell::new(None);
        for term in terms {
            term.interval_recording(&|name| Ok(vars(name)), &failure);
            if matches!(failure.get(), Some(Failure::Domain(_))) {
                break;
            }
        }
        failure.get()
    }

    fn pairs(&self) -> impl Iterator<Item = (&Scalar, CmpOp, &Scalar)> {
        let left = std::iter::once(&self.first).chain(self.links.iter().map(|(_, rhs)| rhs));
        left.zip(&self.links)
            .map(|(lhs, (op, rhs))| (lhs, *op, rhs))
    }

    /// Exact comparisons of rational multiples of one power of pi (positive, so order-preserving); the
    /// value is the first side's, when it is a plain rational in coherent units.
    fn exact(&self, vars: &Symbols) -> Option<(Option<Q>, bool, String)> {
        let (mut lhs, pi_pow) = self.first.exact_pi(vars)?;
        let first = (pi_pow == 0).then(|| lhs.clone());
        let mut failure = String::new();
        for (op, rhs) in &self.links {
            let (rhs, r) = rhs.exact_pi(vars)?;
            if r != pi_pow && !(lhs.is_zero() && rhs.is_zero()) {
                return None;
            }
            if !exact_comparison(&lhs, *op, &rhs) && failure.is_empty() {
                failure = format_comparison(&lhs, *op, &rhs);
                if pi_pow != 0 {
                    failure = format!("{failure} (in pi^{pi_pow})");
                }
            }
            lhs = rhs;
        }
        Some((first, failure.is_empty(), failure))
    }
}

fn exact_comparison(a: &Q, op: CmpOp, b: &Q) -> bool {
    match op {
        CmpOp::Eq => a == b,
        CmpOp::Ne => a != b,
        CmpOp::Lt => a < b,
        CmpOp::Le => a <= b,
        CmpOp::Gt => a > b,
        CmpOp::Ge => a >= b,
    }
}

fn format_comparison(a: &Q, op: CmpOp, b: &Q) -> String {
    let comparator = match op {
        CmpOp::Eq => "==",
        CmpOp::Ne => "!=",
        CmpOp::Lt => "<",
        CmpOp::Le => "<=",
        CmpOp::Gt => ">",
        CmpOp::Ge => ">=",
    };
    format!("{} {comparator} {}", q_canonical(a), q_canonical(b))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Certificate {
    Holds,
    Fails,
    Unknown,
}

fn interval_comparison(a: &Interval, op: CmpOp, b: &Interval) -> Certificate {
    let disjoint = a.hi < b.lo || b.hi < a.lo;
    let equal = a.is_point() && b.is_point() && a.lo == b.lo;
    let (holds, fails) = match op {
        CmpOp::Eq => (equal, disjoint),
        CmpOp::Ne => (disjoint, equal),
        CmpOp::Lt => (a.hi < b.lo, a.lo >= b.hi),
        CmpOp::Le => (a.hi <= b.lo, a.lo > b.hi),
        CmpOp::Gt => (a.lo > b.hi, a.hi <= b.lo),
        CmpOp::Ge => (a.lo >= b.hi, a.hi < b.lo),
    };
    match (holds, fails) {
        (true, _) => Certificate::Holds,
        (_, true) => Certificate::Fails,
        _ => Certificate::Unknown,
    }
}

fn format_box(value: &Interval) -> String {
    format!("[{}, {}]", q_canonical(&value.lo), q_canonical(&value.hi))
}

fn point_intervals(points: &Symbols) -> BTreeMap<String, Interval> {
    points
        .iter()
        .filter_map(|(name, scalar)| {
            Some((name.clone(), Interval::point(scalar.number()?.clone())))
        })
        .collect()
}

fn coordinate_witness(vars: &BTreeMap<String, Interval>) -> String {
    vars.iter()
        .map(|(name, value)| format!("{name} = {}", format_box(value)))
        .collect::<Vec<_>>()
        .join(", ")
}

fn check_points(comparison: &Comparison, points: &Symbols) -> Option<(Certificate, String)> {
    let vars = point_intervals(points);
    let mut result = Certificate::Holds;
    let mut detail = String::new();
    for (a, op, b) in comparison.pairs() {
        let (Some(a_iv), Some(b_iv)) = (a.interval(&vars), b.interval(&vars)) else {
            result = Certificate::Unknown;
            continue;
        };
        let mut certificate = interval_comparison(&a_iv, op, &b_iv);
        if certificate == Certificate::Unknown
            && let Some(difference) = Ratio::difference(a, b)
            && let Some(value) = difference.expression().exact_at(points)
        {
            if !exact_comparison(&value, op, &q_zero()) {
                return Some((
                    Certificate::Fails,
                    format!(
                        "{} for the difference at {}",
                        format_comparison(&value, op, &q_zero()),
                        coordinate_witness(&vars)
                    ),
                ));
            }
            certificate = Certificate::Holds;
        }
        let (a, b) = (a_iv, b_iv);
        if certificate == Certificate::Fails {
            return Some((
                certificate,
                format!(
                    "{} {op:?} {} at {}",
                    format_box(&a),
                    format_box(&b),
                    coordinate_witness(&vars)
                ),
            ));
        }
        if certificate == Certificate::Unknown {
            result = certificate;
        }
        detail = format!("{} {op:?} {}", format_box(&a), format_box(&b));
    }
    Some((result, detail))
}

#[doc(hidden)]
pub struct Problem {
    pub bounds: Vec<BoundVariable>,
    pub comparison: Comparison,
}

impl Problem {
    fn structured_issue(&self, witnesses: Option<&Symbols>) -> Option<Failure> {
        if let Some(witnesses) = witnesses
            && let WitnessPoints::Bound(points) = witness_points(&self.bounds, witnesses)
        {
            let vars = point_intervals(&points);
            return self
                .comparison
                .structured_issue(&|name| vars.get(name).cloned());
        }
        let vars = self
            .bounds
            .iter()
            .filter_map(|b| Some((b.symbol.as_str(), b.range.interval()?)))
            .collect::<BTreeMap<_, _>>();
        self.comparison
            .structured_issue(&|name| vars.get(name).cloned())
    }

    fn preflight_issue(
        &self,
        method: &str,
        witnesses: &Symbols,
        point_witness: Option<&Symbols>,
    ) -> Option<Disposition> {
        let structured = self
            .structured_issue(point_witness)
            .map(structured_disposition);
        if matches!(structured, Some(Disposition::Blocked { .. })) {
            return structured;
        }
        let table = self.table_issue(method, witnesses);
        if matches!(table, Some(Disposition::Blocked { .. })) {
            return table;
        }
        structured.or(table)
    }

    fn has_exists(&self) -> bool {
        self.bounds
            .iter()
            .any(|bound| bound.kind == QuantifierKind::Exists)
    }
}

fn structured_disposition(issue: Failure) -> Disposition {
    match issue {
        Failure::Domain(_) => blocked(RefusalReason::DomainViolation, issue.detail()),
        Failure::Unresolved(_) => unresolved(UnresolvedReason::BoundTooLoose, issue.detail()),
        Failure::WorkLimit(_) => unresolved(UnresolvedReason::WorkLimit, issue.detail()),
        Failure::Unsupported(_) => blocked(RefusalReason::Unsupported, issue.detail()),
    }
}

struct Checker<'a> {
    certified: Option<&'a certified::Inputs<'a>>,
    typed_tables: &'a BTreeMap<String, TypedTable>,
    artifacts: &'a BTreeMap<String, LoadedArtifact>,
    program: &'a ResolvedProgram,
    claim: &'a ResolvedClaim,
    assumptions: &'a AssumptionLedger,
}

struct LoweredGoal<'a> {
    verb: Option<Verb>,
    prop: &'a Prop,
    scope: Scope<'a>,
    bounds: Vec<BoundVariable>,
}

impl<'a> Checker<'a> {
    fn run(&self, measures: &mut Measures) -> Disposition {
        for judge in &self.claim.judges {
            if let Judge::At(bindings) = &judge.node
                && let Some(theory) = self.program.claim_theory(&self.claim.goal)
                && let Some(detail) = bindings.iter().find_map(|binding| {
                    crate::roles::replaced_binding(self.program, theory, &binding.name.text)
                })
            {
                return blocked(RefusalReason::IncompatibleConditioning, &detail);
            }
        }
        let method = self.claim.method.name.text.as_str();
        if method == "ode_enclosure" {
            return self.ode_enclosure(measures);
        }
        if !matches!(
            method,
            "exact_rational"
                | "exact_enumeration"
                | "exact_symbolic"
                | "exact_scaling"
                | "exact_witness"
                | "sos_certificate"
                | "finite_monotone_bound"
                | "interval_enclosure"
                | "exact_quadrature"
                | "certified_quadrature"
                | "asymptotic_ratio"
                | "ode_residual"
        ) {
            return Disposition::Unassessed {
                reason: UnassessedReason::NoApplicableChecker,
            };
        }
        let mut expand = self.expand();
        let Some(witnesses) = self.bindings(&mut expand) else {
            return expand
                .guards
                .disposition()
                .or_else(|| expand.limit())
                .unwrap_or_else(|| {
                    unresolved(
                        UnresolvedReason::OptimizerInconclusive,
                        "claim bindings are not exact scalars",
                    )
                });
        };
        let result = match method {
            "exact_scaling" => self.scaling(&expand),
            "asymptotic_ratio" => self.asymptotic(&expand, measures),
            "ode_residual" => self.ode(&expand, measures),
            _ => self.goal(&expand).and_then(|goal| {
                let LoweredGoal {
                    verb,
                    prop,
                    scope,
                    bounds,
                } = match goal {
                    Ok(goal) => goal,
                    Err(error) => return Some(table_disposition(error)),
                };
                let mut problems = Vec::new();
                collect_problems(
                    &expand,
                    prop,
                    scope,
                    bounds,
                    &mut problems,
                    MAX_LOWERING_DEPTH,
                )?;
                if problems
                    .iter()
                    .any(|p| p.bounds.iter().any(|b| b.range.is_empty()))
                {
                    return Some(blocked(
                        RefusalReason::DomainViolation,
                        "quantifier interval is empty",
                    ));
                }
                if method != "exact_witness" && problems.iter().any(Problem::has_exists) {
                    return None;
                }
                let point_witness = (method == "exact_witness" || verb == Some(Verb::Conflicts))
                    .then_some(&witnesses);
                let mut unresolved = None;
                for problem in &problems {
                    if let Some(issue) = problem.preflight_issue(method, &witnesses, point_witness)
                    {
                        if matches!(issue, Disposition::Blocked { .. }) {
                            return Some(issue);
                        }
                        unresolved.get_or_insert(issue);
                    }
                }
                if unresolved.is_some() {
                    return unresolved;
                }
                match method {
                    "exact_rational" | "exact_enumeration" | "exact_quadrature" => {
                        rational_claim(method, &problems, measures)
                    }
                    "exact_symbolic" => symbolic_claim(verb, &problems, &witnesses),
                    "exact_witness" => witness_claim(verb, &problems, &witnesses, measures),
                    "sos_certificate" => sos_claim(&problems, measures),
                    "finite_monotone_bound" => finite_claim(verb, &problems, &witnesses, measures),
                    "interval_enclosure" | "certified_quadrature" => {
                        interval_claim(method == "certified_quadrature", &problems, measures)
                    }
                    _ => None,
                }
            }),
        };
        if let Some(disposition) = expand.guards.disposition() {
            return disposition;
        }
        if matches!(
            result,
            Some(Disposition::Evaluated {
                outcome: Outcome::ConditionalResult { .. }
            })
        ) {
            let accepts = self.check_accepts(&expand);
            if let Some(disposition) = expand.guards.disposition().or(accepts) {
                return disposition;
            }
        }
        result.or_else(|| expand.limit()).unwrap_or_else(|| {
            let reason = match method {
                "interval_enclosure" | "certified_quadrature" | "finite_monotone_bound" => {
                    UnresolvedReason::BoundTooLoose
                }
                _ => UnresolvedReason::OptimizerInconclusive,
            };
            unresolved(
                reason,
                "claim could not be certified by the selected method",
            )
        })
    }

    fn expand(&self) -> Expand<'a> {
        Expand {
            typed_tables: Some(self.typed_tables),
            artifacts: Some(self.artifacts),
            check_arguments: Cell::new(false),
            parameter_bindings: None,
            share_lets: matches!(
                self.claim.method.name.text.as_str(),
                "exact_rational"
                    | "exact_witness"
                    | "interval_enclosure"
                    | "certified_quadrature"
                    | "ode_residual"
            ),
            candidate_only: false,
            exact_pi: self.claim.method.name.text == "exact_rational",
            program: self.program,
            bindings: Symbols::new(),
            nodes: Cell::new(MAX_LOWERING_NODES),
            definitions: Cell::new(MAX_DEF_EXPANSIONS),
            exhausted: Cell::new(None),
            guards: GuardChecks::default(),
            track_ranges: self.program.has_def_guards(),
        }
    }

    fn check_accepts(&self, expand: &Expand<'a>) -> Option<Disposition> {
        let mut unknown = false;
        let mut failure = None;
        for judge in &self.claim.judges {
            let Judge::Accept(expr) = &judge.node else {
                continue;
            };
            let scope = Scope {
                parameters: expand.parameter_bindings.clone(),
                ..Scope::default()
            };
            let Some(comparison) = Comparison::from_expr(expand, &scope, expr) else {
                unknown = true;
                continue;
            };
            let problem = Problem {
                bounds: Vec::new(),
                comparison,
            };
            let points = Symbols::new();
            if let Some(issue) = problem.preflight_issue("exact_rational", &points, None) {
                if matches!(issue, Disposition::Blocked { .. }) {
                    return Some(issue);
                }
                failure.get_or_insert(issue);
                continue;
            }
            let comparison = problem.comparison;
            let checked = comparison
                .exact(&points)
                .map(|(_, holds, detail)| (holds, EXACT, detail))
                .or_else(|| {
                    let (certificate, detail) = check_points(&comparison, &points)?;
                    match certificate {
                        Certificate::Holds => Some((true, ENCLOSURE, detail)),
                        Certificate::Fails => Some((false, ENCLOSURE, detail)),
                        Certificate::Unknown => None,
                    }
                });
            match checked {
                Some((false, kind, detail)) => {
                    failure
                        .get_or_insert_with(|| conflict(kind, format!("accept clause: {detail}")));
                }
                Some((true, _, _)) => {}
                None => unknown = true,
            }
        }
        failure.or_else(|| {
            unknown.then(|| {
                unresolved(
                    UnresolvedReason::OptimizerInconclusive,
                    "an accept clause could not be certified",
                )
            })
        })
    }

    fn bindings(&self, expand: &mut Expand<'a>) -> Option<Symbols> {
        let scope = Scope::default();
        let mut witnesses = Symbols::new();
        let mut at = Symbols::new();
        for judge in &self.claim.judges {
            if let Judge::At(bindings) | Judge::Witness(bindings) = &judge.node {
                for binding in bindings {
                    let value = binding.value.exact()?;
                    let value = Scalar::Number(expand.scalar(value, &scope)?.exact()?);
                    expand
                        .bindings
                        .insert(binding.name.text.clone(), value.clone());
                    if matches!(judge.node, Judge::Witness(_)) {
                        witnesses.insert(binding.name.text.clone(), value);
                    } else {
                        at.insert(binding.name.text.clone(), value);
                    }
                }
            }
        }
        if let Some(decl) = self.program.claim_theory(&self.claim.goal) {
            at.retain(|name, _| decl.params.iter().any(|p| p.name.text == *name));
            expand.parameter_bindings = Some(Theory {
                decl,
                params: Rc::new(at),
            });
        }
        Some(witnesses)
    }

    fn goal(&self, expand: &Expand<'a>) -> Option<Result<LoweredGoal<'a>, TableError>> {
        let scope = Scope {
            certified: self.certified,
            parameters: expand.parameter_bindings.clone(),
            ..Scope::default()
        };
        match &self.claim.goal {
            Goal::Prop(prop) => Some(Ok(LoweredGoal {
                verb: None,
                bounds: Vec::new(),
                prop,
                scope,
            })),
            Goal::Relation {
                subject,
                verb,
                condition,
            } => {
                let (path, args) = match &condition.kind {
                    ExprKind::Call { callee, args } => (callee, args.as_slice()),
                    ExprKind::Name(path) => (path, &[][..]),
                    _ => return None,
                };
                let condition = self.program.conditions.get(&path.dotted())?;
                expand.check_arguments.set(true);
                let bound = (|| {
                    let subject = expand.subject(subject, &scope)?;
                    let scope = Scope {
                        parameters: Some(subject.clone()),
                        ..scope
                    };
                    let mut names = Vec::new();
                    let mut theories = BTreeMap::new();
                    for param in &condition.params {
                        if type_is(&param.ty, "Theory") {
                            theories.insert(param.name.text.clone(), subject.decl);
                        } else {
                            names.push(param.name.text.as_str());
                        }
                    }
                    let locals = expand.bind(&names, args, &scope, MAX_LOWERING_DEPTH)?;
                    Some((subject, scope, names, theories, locals))
                })();
                expand.check_arguments.set(false);
                let (subject, scope, names, theories, locals) = bound?;
                if locals.len() != names.len() {
                    return None;
                }
                let bounds: Vec<_> = expand
                    .program
                    .theories
                    .get(&subject.decl.name)?
                    .params
                    .iter()
                    .filter_map(|param| {
                        let name = &param.name.text;
                        if subject.params.contains_key(name) {
                            return None;
                        }
                        let (lo, hi) = param.bounds.as_ref()?;
                        Some(BoundVariable {
                            kind: QuantifierKind::Forall,
                            name: name.clone(),
                            symbol: format!("@param:{}.{name}", subject.decl.name),
                            range: Range {
                                lo: Some(expand.scalar(lo, &scope)?.exact()?),
                                hi: Some(expand.scalar(hi, &scope)?.exact()?),
                                lo_closed: true,
                                hi_closed: true,
                            },
                        })
                    })
                    .collect();
                let intervals = bounds
                    .iter()
                    .filter_map(|bound| Some((bound.symbol.clone(), bound.range.interval()?)))
                    .collect();
                let mut issue = None;
                for argument in subject.params.values().chain(locals.values()) {
                    match check_relation_argument(argument, &bounds, &intervals) {
                        Err(error @ TableError::Domain(_)) => return Some(Err(error)),
                        Err(error) => issue = Some(error),
                        Ok(()) => {}
                    }
                }
                if let Some(error) = issue {
                    return Some(Err(error));
                }
                Some(Ok(LoweredGoal {
                    verb: Some(*verb),
                    bounds: if *verb == Verb::Supports
                        && self.claim.method.name.text == "exact_symbolic"
                    {
                        bounds
                    } else {
                        Vec::new()
                    },
                    prop: &condition.body,
                    scope: Scope {
                        locals,
                        theories,
                        parameters: Some(subject),
                        ..scope
                    },
                }))
            }
        }
    }
}

fn check_relation_argument(
    argument: &Scalar,
    bounds: &[BoundVariable],
    intervals: &BTreeMap<String, Interval>,
) -> Result<(), TableError> {
    if argument.exact_pi(&Symbols::new()).is_some() {
        return Ok(());
    }
    let evaluation = TableEvaluation {
        arithmetic: ArithmeticScope::GuardedArguments,
        ..TableEvaluation::default()
    };
    let value = argument.interval_checked(&|name| intervals.get(name).cloned(), &evaluation);
    if evaluation.finish(value)?.is_some() || defined_on(argument, bounds) {
        Ok(())
    } else {
        Err(TableError::Indeterminate(
            "could not certify the domain of a relation argument".into(),
        ))
    }
}

impl Problem {
    fn table_issue(&self, method: &str, witnesses: &Symbols) -> Option<Disposition> {
        let point = if method == "exact_witness" {
            match witness_points(&self.bounds, witnesses) {
                WitnessPoints::Bound(points) => Some(points),
                _ => return None,
            }
        } else {
            self.bounds.is_empty().then(Symbols::new)
        };
        let domain = point.as_ref().map(point_intervals).unwrap_or_else(|| {
            self.bounds
                .iter()
                .filter_map(|b| Some((b.symbol.clone(), b.range.interval()?)))
                .collect()
        });
        let terms = std::iter::once(&self.comparison.first)
            .chain(self.comparison.links.iter().map(|(_, rhs)| rhs));
        let mut indeterminate = None;
        for term in terms {
            match table_error_at(term, point.as_ref(), &domain) {
                Some(error @ TableError::Domain(_)) => return Some(table_disposition(error)),
                Some(error) => {
                    indeterminate.get_or_insert(error);
                }
                None => {}
            }
        }
        indeterminate.map(table_disposition)
    }
}

fn table_error_at(
    term: &Scalar,
    point: Option<&Symbols>,
    domain: &BTreeMap<String, Interval>,
) -> Option<TableError> {
    let has_table = term.has_table_operation();
    let mut has_power = false;
    let mut has_guard = false;
    term.visit_while(&mut |node| {
        has_power |= matches!(node, Scalar::Power(..) | Scalar::Call(Function::Sqrt, _));
        has_guard |= matches!(node, Scalar::Call(Function::CheckDomain, _));
        !has_guard
    });
    if !has_table && !has_power && !has_guard {
        return None;
    }
    if let Some(point) = point {
        let tables = TableEvaluation::default();
        let value = term.exact_checked(
            &|name| Some((point.get(name)?.number()?.clone(), 0)),
            &tables,
        );
        match tables.finish(value) {
            Ok(Some(_)) => return None,
            Err(error @ TableError::Domain(_)) => return Some(error),
            _ => {}
        }
    }
    let tables = TableEvaluation {
        arithmetic: if has_guard {
            ArithmeticScope::GuardedArguments
        } else if has_table {
            ArithmeticScope::Expression
        } else {
            ArithmeticScope::PowerDomainsOnly
        },
        ..TableEvaluation::default()
    };
    let value = term.interval_checked(&|name| domain.get(name).cloned(), &tables);
    tables
        .finish(value)
        .err()
        .filter(|error| matches!(error, TableError::Domain(_)) || has_table)
}

fn table_disposition(error: TableError) -> Disposition {
    match error {
        TableError::Domain(detail) => blocked(RefusalReason::DomainViolation, &detail),
        TableError::Indeterminate(detail) => unresolved(UnresolvedReason::BoundTooLoose, &detail),
        TableError::WorkLimit(detail) => unresolved(UnresolvedReason::WorkLimit, &detail),
    }
}

fn collect_problems<'a>(
    expand: &Expand<'a>,
    prop: &Prop,
    mut scope: Scope<'a>,
    bounds: Vec<BoundVariable>,
    result: &mut Vec<Problem>,
    depth: u32,
) -> Option<()> {
    let depth = expand.deeper(depth)?;
    expand.spend_nodes(1)?;
    match prop {
        Prop::Holds(expr) => {
            collect_conjuncts(expand, expr, &scope, &bounds, result, depth)?;
        }
        Prop::Forall { var, domain, body } | Prop::Exists { var, domain, body } => match domain {
            Domain::Family(table) => {
                if matches!(prop, Prop::Exists { .. })
                    || bounds
                        .iter()
                        .any(|bound| bound.kind == QuantifierKind::Exists)
                {
                    return None;
                }
                let first = result.len();
                let table = expand.program.tables.get(&table.dotted())?;
                expand.visit_rows(Table::Inline(table), 128, |row| {
                    scope.rows.insert(var.text.clone(), row);
                    collect_problems(expand, body, scope.clone(), bounds.clone(), result, depth)
                })?;
                if result[first..].iter().any(Problem::has_exists) {
                    return None;
                }
            }
            Domain::Interval { .. } => {
                let range = Range::from_domain(expand, &scope, domain)?;
                let symbol = if bounds.iter().any(|bound| bound.symbol == var.text) {
                    format!("{}@{}", var.text, bounds.len())
                } else {
                    var.text.clone()
                };
                scope.rows.remove(&var.text);
                scope
                    .locals
                    .insert(var.text.clone(), Scalar::Variable(symbol.clone()));
                if expand.track_ranges
                    && let Some(interval) = range.interval()
                {
                    Rc::make_mut(&mut scope.ranges).insert(symbol.clone(), interval);
                }
                let mut bounds = bounds;
                if let Some(interval) = range.interval() {
                    Rc::make_mut(&mut scope.intervals).insert(symbol.clone(), interval);
                }
                bounds.push(BoundVariable {
                    kind: if matches!(prop, Prop::Exists { .. }) {
                        QuantifierKind::Exists
                    } else if scope
                        .certified
                        .is_some_and(|inputs| inputs.offsets.contains(&var.text))
                    {
                        QuantifierKind::Enclosure
                    } else {
                        QuantifierKind::Forall
                    },
                    name: var.text.clone(),
                    symbol,
                    range,
                });
                collect_problems(expand, body, scope, bounds, result, depth)?;
            }
        },
        _ => return None,
    }
    Some(())
}

fn collect_conjuncts<'a>(
    expand: &Expand<'a>,
    expr: &Expr,
    scope: &Scope<'a>,
    bounds: &[BoundVariable],
    result: &mut Vec<Problem>,
    depth: u32,
) -> Option<()> {
    let depth = expand.deeper(depth)?;
    expand.spend_nodes(1)?;
    if let ExprKind::Binary {
        op: BinOp::And,
        lhs,
        rhs,
    } = &expr.kind
    {
        if bounds.iter().any(|b| b.kind == QuantifierKind::Exists) {
            return None;
        }
        collect_conjuncts(expand, lhs, scope, bounds, result, depth)?;
        return collect_conjuncts(expand, rhs, scope, bounds, result, depth);
    }
    let comparison = Comparison::from_expr(expand, scope, expr).or_else(|| {
        if !matches!(&expr.kind, ExprKind::Name(_) | ExprKind::Call { .. }) {
            return None;
        }
        Some(Comparison {
            first: expand.predicate(expr, scope, depth)?,
            links: vec![(CmpOp::Eq, Scalar::int(1))],
            first_is_mod: false,
        })
    })?;
    result.push(Problem {
        bounds: bounds.to_vec(),
        comparison,
    });
    Some(())
}

#[doc(hidden)]
pub mod analytic;
mod certified;
mod ode;
#[doc(hidden)]
pub mod symbolic;
mod taylor;
use analytic::*;
use symbolic::*;
