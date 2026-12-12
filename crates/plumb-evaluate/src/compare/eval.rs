use super::*;
use crate::claims::CalculusLocals;
use crate::structured::{self, Failure};
use crate::table::{LookupMatch, Table, TableError, integer_range, row_index};
use plumb_syntax::ast::InterpolationCall;
use std::borrow::Cow;
use std::rc::Rc;

pub(super) fn eval_calculus<T: Field>(
    ev: &Ev<'_>,
    expr: &Expr,
    env: &Env<T>,
    globals: Option<&Env<T>>,
) -> EvalResult<T> {
    let program = &ev.cx.program.resolved;
    let track_ranges = program.has_def_guards();
    let owner = ev.parameter_theory().map_or("", |t| t.name.as_str());
    let mut ranges: BTreeMap<_, _> = if track_ranges {
        match globals {
            Some(globals) => globals
                .values
                .iter()
                .filter_map(|(name, value)| {
                    Some((format!("@param:{owner}.{name}"), value.guard_range()?.iv()))
                })
                .collect(),
            None => ev
                .cx
                .globals()
                .iter()
                .map(|(name, value)| (format!("@param:{owner}.{name}"), value.iv()))
                .collect(),
        }
    } else {
        BTreeMap::new()
    };
    if track_ranges && ev.reads_root() {
        for (name, value) in env.refined_parameters(ev.theory) {
            if let Some(range) = value.guard_range() {
                ranges.insert(format!("@param:{owner}.{name}"), range.iv());
            }
        }
    }
    let mut bindings = Vec::new();
    let mut captures = BTreeMap::new();
    let locals = env.calculus_locals(&mut bindings, &mut captures);
    if track_ranges {
        for (index, (_, name, env)) in bindings.iter().enumerate() {
            if let Some(range) = env.values.get(*name).and_then(Field::guard_range) {
                ranges.insert(format!("@local:{index}"), range.iv());
            }
        }
    }
    let term = crate::claims::calculus(
        program,
        Some(&ev.cx.program.typed_tables),
        Some(&ev.cx.program.artifacts),
        crate::claims::derivative::CalculusTheories {
            lexical: ev.theory,
            instance: ev.instance,
            selected: ev.parameter_theory(),
        },
        expr,
        locals,
        ranges,
    )
    .map_err(|guard| match guard {
        Some((violated, detail)) => EvalError::DefGuard(DefGuardFailure {
            violated,
            retry: false,
            exhausted: false,
            detail,
        }),
        None => domain(),
    })?;

    let lookup = |n: &str| {
        if let Some((owner, member)) = crate::claims::parameter_symbol(n) {
            let owner = ev
                .cx
                .program
                .resolved
                .theories
                .get(owner)
                .ok_or_else(domain)?;
            if !program.reads_parameter(owner, member, false)
                || !matches!(
                    ev.parameter_source(owner, member),
                    Some(ParameterSource::Binding)
                )
            {
                return Err(unbound_parameter(owner, member));
            }
            if ev.reads_root()
                && let Some(value) = env.free_refinements.get(member)
            {
                return Ok(Some(value.clone()));
            }
            match globals {
                Some(g) => g.lookup(member).map(|value| value.cloned()),
                None => Ok(ev.cx.globals().get(member).and_then(T::lift)),
            }
        } else {
            let index: usize = n
                .strip_prefix("@local:")
                .and_then(|s| s.parse().ok())
                .ok_or_else(domain)?;
            let (_, name, captured) = bindings.get(index).ok_or_else(domain)?;
            captured.lookup(name).map(|v| v.cloned())
        }
    };
    calculus_value(&term, &lookup, ev)
}

pub(super) fn calculus_value<T: Field>(
    e: &crate::claims::Scalar,
    lookup: &impl Fn(&str) -> EvalResult<Option<T>>,
    ev: &Ev<'_>,
) -> EvalResult<T> {
    use crate::claims::{Function as F, Scalar as S};
    ev.cx.step()?;
    let v = |e: &S| calculus_value(e, lookup, ev);
    let binary = |a: &S, b: &S, op: fn(&T, &T) -> Option<T>| {
        let (a, b) = strict_operands(v(a), || v(b))?;
        op(&a, &b).ok_or_else(domain)
    };
    let constant = |e: &S| v(e)?.constant().ok_or_else(domain).map(|r| r.iv());
    match e {
        S::Number(q) => lift(Real::Exact(q.clone())),
        S::Variable(n) => lookup(n)?.ok_or_else(domain),
        S::Sum(a, b) => binary(a, b, T::add),
        S::Difference(a, b) => binary(a, b, T::sub),
        S::Product(a, b) => binary(a, b, T::mul),
        S::Quotient(a, b) => {
            let (a, b) = strict_operands(v(a), || v(b))?;
            divide(&a, &b)
        }
        S::Power(a, b) => {
            let (a, b) = strict_operands(v(a), || v(b))?;
            power(&a, &b)
        }
        S::Call(f, args) => match (f, args.as_slice()) {
            (F::TableError(error), _) => Err(error.clone().into()),
            (F::Invalid(failure), _) => Err((*failure).into()),
            (F::CheckDomain, _) => strict_values(args.iter().map(v))?.pop().ok_or_else(domain),
            (F::Index, [index, items @ ..]) => {
                let index = constant(index)
                    .and_then(|index| structured::index(&index, items.len()).map_err(Into::into));
                let (i, mut values) =
                    strict_operands(index, || strict_values(items.iter().map(v)))?;
                Ok(values.swap_remove(i))
            }
            (F::Len, items) => {
                strict_values(items.iter().map(v))?;
                lift(Real::int(items.len() as i128))
            }
            (F::Interp(grid), [x, rest @ ..]) => {
                let x = constant(x).and_then(|x| {
                    if let Ok(grid) = grid {
                        grid.check_query(&x)?;
                    }
                    Ok(x)
                });
                let inputs = strict_operands(x, || {
                    let bound = match rest {
                        [] => None,
                        [bound] => Some(constant(bound)?),
                        _ => return Err(domain()),
                    };
                    structured::check_bound(bound.as_ref())?;
                    Ok(bound)
                });
                let (grid, (x, bound)) =
                    strict_operands(grid.as_ref().map_err(|err| (*err).into()), || inputs)?;
                let enclosure = grid.enclose(&x, bound.as_ref())?;
                ev.cx.record_interpolation(grid, bound.as_ref(), &enclosure);
                lift(Real::from_interval(enclosure))
            }
            (F::Elementary(op), [a]) => v(a)?.elementary(*op).ok_or_else(domain),
            (F::Pi, []) => lift(Real::from_interval(Interval::pi())),
            (F::UnitPi, []) => lift(Real::tracked(q_one(), 1)),
            (F::Choice, [g, a, b]) => {
                let guard = v(g)?.guard_range().ok_or_else(domain)?.iv();
                if guard.is_point() {
                    v(if guard.is_zero() { b } else { a })
                } else if T::smooth() {
                    Err(domain())
                } else {
                    merge_arms(v(a), v(b))
                }
            }
            (F::Compare(op), [a, b]) => {
                let (a, b) = strict_operands(v(a), || v(b))?;
                let (a, b) = (
                    a.guard_range().ok_or_else(domain)?,
                    b.guard_range().ok_or_else(domain)?,
                );
                if T::smooth() && a.iv().compare(CmpOp::Ne, &b.iv()) != Some(true) {
                    return Err(domain());
                }
                let t = match cmp3(*op, &a, &b) {
                    Some(t) => Real::int(i128::from(t)),
                    None => Real::from_interval(Interval::new(q_zero(), q_one())),
                };
                lift(t)
            }
            (F::And | F::Or, [a, b]) => {
                let (a, b) = strict_operands(v(a), || v(b))?;
                let (a, b) = (
                    a.guard_range().ok_or_else(domain)?,
                    b.guard_range().ok_or_else(domain)?,
                );
                lift(if *f == F::And { a.min(&b) } else { a.max(&b) })
            }
            (F::Not, [a]) => lift::<T>(Real::int(1))?.sub(&v(a)?).ok_or_else(domain),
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
                    _ => return Err(domain()),
                };
                ev.builtin(name, strict_values(args.iter().map(v))?)
            }
        },
        S::Integral {
            variable,
            lo,
            hi,
            body,
        } => v(&crate::claims::polynomial_integral(variable, lo, hi, body).ok_or_else(domain)?),
        S::Unsupported => Err(domain()),
    }
}

pub(super) fn guard_truth<T: Field>(
    guard: &Expr,
    stable: bool,
    scan: bool,
    eval: &impl Fn(&Expr) -> EvalResult<T>,
) -> EvalResult<Option<bool>> {
    match &guard.kind {
        ExprKind::Chain { first, links } => {
            let mut errors = GuardScan::new(scan);
            let range = |e| {
                eval(e)
                    .and_then(|v| Ok((v.guard_range().ok_or_else(domain)?, v.constant().is_some())))
            };
            let mut a = errors.visit(range(first))?;
            let mut result = Some(true);
            for (op, rhs) in links {
                let b = errors.visit(range(rhs))?;
                if let (Some((a, ca)), Some((b, cb))) = (&a, &b) {
                    let t = if stable
                        && T::smooth()
                        && (!ca || !cb)
                        && a.iv().compare(CmpOp::Ne, &b.iv()) != Some(true)
                    {
                        None
                    } else {
                        cmp3(*op, a, b)
                    };
                    result = and3(result, t);
                }
                if !scan && result == Some(false) {
                    break;
                }
                a = b;
            }
            errors.finish(Ok(result))
        }
        ExprKind::Unary {
            op: UnOp::Not,
            operand,
        } => Ok(guard_truth(operand, stable, scan, eval)?.map(|t| !t)),
        ExprKind::Binary {
            op: op @ (BinOp::And | BinOp::Or),
            lhs,
            rhs,
        } => {
            let decisive = Some(*op == BinOp::Or);
            if !scan {
                let a = guard_truth(lhs, stable, scan, eval);
                if a.as_ref().is_ok_and(|&a| a == decisive) {
                    return Ok(decisive);
                }
                let b = guard_truth(rhs, stable, scan, eval);
                if b.as_ref().is_ok_and(|&b| b == decisive) {
                    return Ok(decisive);
                }
                return Ok(if *op == BinOp::And {
                    and3(a?, b?)
                } else {
                    or3(a?, b?)
                });
            }
            let mut errors = GuardScan::new(scan);
            let a = errors
                .visit(guard_truth(lhs, stable, scan, eval))?
                .flatten();
            let b = errors
                .visit(guard_truth(rhs, stable, scan, eval))?
                .flatten();
            errors.finish(Ok(if *op == BinOp::And {
                and3(a, b)
            } else {
                or3(a, b)
            }))
        }
        _ => Err(domain()),
    }
}

#[derive(Clone, Debug)]
#[doc(hidden)]
pub struct DefGuardFailure {
    pub violated: bool,
    pub retry: bool,
    /// An evaluation limit, not the guard's enclosure, left it undecided.
    pub exhausted: bool,
    pub detail: String,
}

#[derive(Clone, Debug)]
#[doc(hidden)]
pub enum EvalError {
    AxisMismatch(String),
    Unbound(String),
    Domain(String),
    Unresolved(String),
    PartialDomain(String),
    Failed(String),
    /// A fixed evaluation limit was reached; the detail names it.
    WorkLimit(String),
    Unsupported(String),
    UnavailableStatistic(String),
    DefGuard(DefGuardFailure),
}

impl From<String> for EvalError {
    fn from(detail: String) -> Self {
        Self::Failed(detail)
    }
}

impl From<&str> for EvalError {
    fn from(detail: &str) -> Self {
        detail.to_owned().into()
    }
}

impl std::fmt::Display for EvalError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::AxisMismatch(detail)
            | Self::Failed(detail)
            | Self::WorkLimit(detail)
            | Self::Unsupported(detail)
            | Self::Unbound(detail)
            | Self::Domain(detail)
            | Self::Unresolved(detail)
            | Self::PartialDomain(detail)
            | Self::UnavailableStatistic(detail)
            | Self::DefGuard(DefGuardFailure { detail, .. }) => f.write_str(detail),
        }
    }
}

impl EvalError {
    pub(super) fn halt_with(self, fallback: impl FnOnce(String) -> Halt) -> Halt {
        match self {
            Self::Failed(detail)
            | Self::Unbound(detail)
            | Self::PartialDomain(detail)
            | Self::UnavailableStatistic(detail) => fallback(detail),
            Self::AxisMismatch(detail) => Halt::Blocked(RefusalReason::AxisMismatch, None, detail),
            Self::Domain(detail) => Halt::Blocked(RefusalReason::DomainViolation, None, detail),
            Self::Unresolved(detail) => Halt::Unresolved(detail),
            Self::WorkLimit(detail) => Halt::WorkLimit(detail),
            Self::Unsupported(detail) => Halt::Blocked(RefusalReason::Unsupported, None, detail),
            Self::DefGuard(failure) => Halt::DefGuard(failure),
        }
    }
}

pub(super) fn check_def_guard<T: Field>(
    def: &Def,
    scan: bool,
    eval: impl Fn(&Expr) -> EvalResult<T>,
) -> EvalResult<()> {
    let Some(guard) = &def.guard else {
        return Ok(());
    };
    let (violated, retry, exhausted) = match guard_truth(guard, false, scan, &eval) {
        Ok(Some(true)) => return Ok(()),
        Ok(Some(false)) => (true, false, false),
        Err(
            err @ (EvalError::AxisMismatch(_)
            | EvalError::DefGuard(_)
            | EvalError::UnavailableStatistic(_)),
        ) => {
            return Err(err);
        }
        Err(EvalError::WorkLimit(_)) => (false, scan, true),
        Err(_) => (false, scan, false),
        Ok(None) => (false, false, false),
    };
    let status = if violated {
        "failed"
    } else {
        "could not be certified"
    };
    Err(EvalError::DefGuard(DefGuardFailure {
        violated,
        retry,
        exhausted,
        detail: format!("domain guard {status} for `{}`", def.name.text),
    }))
}

/// In guard scans, preserve errors while visiting other reached expressions.
pub(super) struct GuardScan {
    enabled: bool,
    error: Option<EvalError>,
}

impl GuardScan {
    pub(super) fn new(enabled: bool) -> Self {
        Self {
            enabled,
            error: None,
        }
    }

    fn priority(error: &EvalError) -> u8 {
        match error {
            EvalError::Failed(_)
            | EvalError::WorkLimit(_)
            | EvalError::Unsupported(_)
            | EvalError::Unbound(_)
            | EvalError::PartialDomain(_)
            | EvalError::Unresolved(_) => 0,
            EvalError::Domain(_) => 0,
            EvalError::UnavailableStatistic(_) => 1,
            EvalError::AxisMismatch(_) => 5,
            EvalError::DefGuard(failure) if failure.violated => 4,
            EvalError::DefGuard(failure) if failure.retry => 3,
            EvalError::DefGuard(_) => 2,
        }
    }

    fn record(&mut self, error: EvalError) {
        if self
            .error
            .as_ref()
            .is_none_or(|previous| Self::priority(previous) < Self::priority(&error))
        {
            self.error = Some(error);
        }
    }

    pub(super) fn visit<T>(&mut self, result: EvalResult<T>) -> EvalResult<Option<T>> {
        match result {
            Ok(value) => Ok(Some(value)),
            Err(error) if self.enabled => {
                self.record(error);
                Ok(None)
            }
            Err(error) => Err(error),
        }
    }

    pub(super) fn finish<T>(self, result: EvalResult<T>) -> EvalResult<T> {
        match (self.error, result) {
            (Some(previous), Err(error)) if Self::priority(&error) > Self::priority(&previous) => {
                Err(error)
            }
            (Some(error), _) => Err(error),
            (None, result) => result,
        }
    }

    pub(super) fn operands<T, U>(
        enabled: bool,
        lhs: EvalResult<T>,
        rhs: impl FnOnce() -> EvalResult<U>,
    ) -> EvalResult<(T, U)> {
        if !enabled {
            return strict_operands(lhs, rhs);
        }
        let mut errors = Self::new(true);
        let a = errors.visit(lhs)?;
        let b = errors.visit(rhs())?;
        errors.finish(a.zip(b).ok_or_else(domain))
    }

    pub(super) fn values<T>(
        enabled: bool,
        values: impl Iterator<Item = EvalResult<T>>,
    ) -> EvalResult<Vec<T>> {
        if !enabled {
            return strict_values(values);
        }
        let mut errors = Self::new(true);
        let mut out = Vec::with_capacity(values.size_hint().0);
        for value in values {
            if let Some(value) = errors.visit(value)? {
                out.push(value);
            }
        }
        errors.finish(Ok(out))
    }

    pub(super) fn bind<T: 'static>(
        &mut self,
        env: &mut Env<T>,
        name: String,
        result: EvalResult<T>,
    ) -> EvalResult<()> {
        match result {
            Ok(value) => env.insert(name, value),
            Err(error) if self.enabled => {
                self.record(error.clone());
                env.defer_error(name, error);
            }
            Err(error) => return Err(error),
        }
        Ok(())
    }
}

pub(super) fn piecewise<T: Field>(
    cx: &Ctx<'_>,
    guard: &Expr,
    yes: &Expr,
    no: &Expr,
    env: &Env<T>,
    scan: bool,
    eval: impl Fn(&Expr, &Env<T>) -> EvalResult<T>,
) -> EvalResult<T> {
    let interpolations = cx.uncertain_interpolations.get();
    let mut errors = GuardScan::new(scan);
    let truth = errors.visit(guard_truth(guard, true, scan, &|e| eval(e, env)))?;
    if let Some(Some(t)) = truth {
        return eval(if t { yes } else { no }, env);
    }
    if T::smooth() && !scan {
        return Err(domain());
    }
    let branch_bounds = |first, rhs| -> EvalResult<Option<(Real, Q)>> {
        if truth.is_none() || cx.uncertain_interpolations.get() != interpolations {
            return Ok(None);
        }
        Ok(eval(first, env)?
            .constant()
            .zip(eval(rhs, env)?.constant().and_then(|v| v.exact().cloned())))
    };
    let arm = |e: &Expr, yes| {
        let mut inner = env.clone();
        if let ExprKind::Chain { first, links } = &guard.kind
            && let ExprKind::Name(p) = &first.kind
            && !p.declaration
            && let [id] = p.segments.as_slice()
            && let [(op, rhs)] = links.as_slice()
            && let Some((v, k)) = branch_bounds(first, rhs)?
        {
            let narrowed = v.iv().restrict(*op, &k, yes);
            let narrowed = lift(Real::from_interval(narrowed))?;
            inner.refine(id.text.clone(), narrowed);
        }
        eval(e, &inner).map_err(|err| match err {
            EvalError::DefGuard(mut failure) => {
                if failure.violated {
                    failure.violated = false;
                    failure.detail =
                        format!("could not certify a piecewise branch: {}", failure.detail);
                }
                failure.retry |= truth.is_none();
                EvalError::DefGuard(failure)
            }
            other => other,
        })
    };
    let left = arm(yes, true);
    let right = arm(no, false);
    if scan {
        if let Err(error @ EvalError::DefGuard(_)) = &left {
            errors.record(error.clone());
        }
        if let Err(error @ EvalError::DefGuard(_)) = &right {
            errors.record(error.clone());
        }
    }
    errors.finish(merge_arms(left, right))
}

fn merge_arms<T: Field>(yes: EvalResult<T>, no: EvalResult<T>) -> EvalResult<T> {
    match (yes, no) {
        (Ok(a), Ok(b)) => a.hull(&b).ok_or_else(domain),
        (Err(e @ EvalError::AxisMismatch(_)), _) | (_, Err(e @ EvalError::AxisMismatch(_))) => {
            Err(e)
        }
        (Err(error @ EvalError::Domain(_)), Err(EvalError::Domain(_))) => Err(error),
        (Err(EvalError::Domain(detail)), _) | (_, Err(EvalError::Domain(detail))) => {
            Err(EvalError::Unresolved(detail))
        }
        (Err(error), _) | (_, Err(error)) => Err(error),
    }
}

fn table<'a>(ev: &Ev<'a>, source: &Expr) -> EvalResult<Table<'a>> {
    Table::get(
        source,
        &ev.cx.program.resolved,
        Some(&ev.cx.program.typed_tables),
    )
    .ok_or_else(|| "expected an inline table or typed table artifact".into())
}

pub(super) fn table_length<T: Field>(
    ev: &Ev<'_>,
    args: &[Arg],
    env: &Env<T>,
) -> Option<EvalResult<T>> {
    let [arg] = args else { return None };
    let ExprKind::Name(path) = &arg.value.kind else {
        return None;
    };
    let p = &ev.cx.program;
    if (!path.declaration && env.contains(&path.dotted()))
        || !p.resolved.is_table_name(path, ev.theory)
    {
        return None;
    }
    let table = Table::get(&arg.value, &p.resolved, Some(&p.typed_tables))?;
    Some(lift(Real::int(table.len() as i128)))
}

fn integer_value<T: Field>(value: &T) -> Option<Q> {
    let value = value.constant()?;
    value.exact().cloned()
}

fn charge_table_row(ev: &Ev<'_>) -> EvalResult<()> {
    ev.cx.step()
}

fn table_cell<'a, T: Field>(
    ev: &Ev<'a>,
    table: &Table<'_>,
    row: usize,
    col: &str,
    eval: impl Fn(&Ev<'a>, &Expr, &Env<T>) -> EvalResult<T>,
) -> EvalResult<T> {
    match table {
        Table::Inline(table) => {
            let col = table
                .columns
                .iter()
                .position(|name| name.text == col)
                .ok_or_else(|| format!("table has no column `{col}`"))?;
            let cell = table
                .rows
                .get(row)
                .and_then(|r| r.cells.get(col))
                .ok_or("missing table cell")?;
            eval(&inline_context(ev), cell, &Env::new())
        }
        Table::Artifact(table) => {
            let (unit, values) = table
                .columns
                .get(col)
                .ok_or_else(|| format!("table has no column `{col}`"))?;
            let scale = crate::num::type_arg_scale(&ev.cx.program.resolved.units, unit)
                .ok_or("column unit has no SI scale")?;
            let value = values.get(row).ok_or("missing table cell")?;
            lift(Real::Exact(value.clone()).scale_unit(&scale))
        }
    }
}

fn inline_context<'a>(ev: &Ev<'a>) -> Ev<'a> {
    Ev {
        theory: None,
        owner: None,
        row: None,
        parameter_theory: ev.parameter_theory(),
        ..*ev
    }
}

pub(super) fn column_value<'a, T: Field>(
    ev: &Ev<'a>,
    base: &Expr,
    column: &str,
    env: &Env<T>,
    eval: impl Fn(&Ev<'a>, &Expr, &Env<T>) -> EvalResult<T>,
) -> EvalResult<T> {
    if let ExprKind::RowIndex {
        table: source,
        index,
    } = &base.kind
    {
        let table = table(ev, source)?;
        let value = eval(ev, index, env)?;
        let index = row_index(
            &Table::name(source),
            integer_value(&value).as_ref(),
            table.len(),
        )?;
        return table_cell(ev, &table, index, column, eval);
    }
    if let ExprKind::Name(p) = &base.kind
        && !p.declaration
        && let Some(value) = env.lookup(&format!("{}[{}]", p.dotted(), column))?
    {
        return Ok(value.clone());
    }
    lift(ev.cell(base, column)?)
}

fn visit_rows<'a: 'env, 'env, T: Field>(
    ev: &Ev<'a>,
    table: &Table<'a>,
    (var, columns): (&str, &BTreeSet<&str>),
    env: &Env<'env, T>,
    eval: &'env impl Fn(&Ev<'a>, &Expr, &Env<T>) -> EvalResult<T>,
    mut visit: impl FnMut(usize, Env<'env, T>) -> EvalResult<()>,
) -> EvalResult<()> {
    let mut base = env.clone();
    base.clear_row(var);
    match table {
        Table::Inline(table) => {
            let cell_context = inline_context(ev);
            for (index, row) in table.rows.iter().enumerate() {
                charge_table_row(ev)?;
                let mut inner = base.clone();
                inner
                    .inline_rows
                    .insert(var.to_owned(), (table.name.clone(), index));
                for (column, cell) in table.columns.iter().zip(&row.cells) {
                    if columns.contains(column.text.as_str()) {
                        inner.defer(
                            format!("{var}[{}]", column.text),
                            ev.cx.uncertain_interpolations.clone(),
                            move || eval(&cell_context, cell, &Env::new()),
                        );
                    }
                }
                visit(index, inner)?;
            }
        }
        Table::Artifact(table) => {
            let columns: Vec<_> = table
                .columns
                .iter()
                .filter(|(col, _)| columns.contains(col.as_str()))
                .map(|(col, (unit, values))| {
                    let scale = crate::num::type_arg_scale(&ev.cx.program.resolved.units, unit)
                        .ok_or("column unit has no SI scale")?;
                    Ok::<_, EvalError>((format!("{var}[{col}]"), scale, values))
                })
                .collect::<EvalResult<_>>()?;
            for index in 0..table.nrows {
                charge_table_row(ev)?;
                let mut inner = base.clone();
                for (key, scale, values) in &columns {
                    let q = values.get(index).ok_or("missing table cell")?;
                    inner.insert(key.clone(), lift(Real::Exact(q.clone()).scale_unit(scale))?);
                }
                visit(index, inner)?;
            }
        }
    }
    Ok(())
}

pub(super) fn lookup_table<'a, T: Field>(
    ev: &Ev<'a>,
    expr: &ExprKind,
    env: &Env<T>,
    eval: impl Fn(&Ev<'a>, &Expr, &Env<T>) -> EvalResult<T>,
) -> EvalResult<T> {
    let ExprKind::Lookup {
        var,
        table: source,
        predicate,
        body,
    } = expr
    else {
        unreachable!("lookup evaluator called on another expression");
    };
    let table = table(ev, source)?;
    let mut matched = LookupMatch::default();
    let mut selected = None;
    let keys = plumb_syntax::ast::row_columns(&var.text, [predicate.as_ref()]);
    visit_rows(
        ev,
        &table,
        (&var.text, &keys),
        env,
        &eval,
        |index, inner| {
            let truth = match guard_truth(predicate, true, ev.cx.guard_scan(), &|e| {
                eval(ev, e, &inner)
            }) {
                Ok(truth) => truth,
                Err(EvalError::Unresolved(_)) => None,
                Err(error) => return Err(error),
            };
            if truth == Some(true) {
                selected = Some(inner);
            }
            matched.record(index, truth);
            Ok(())
        },
    )?;
    let row = matched.finish(&Table::name(source))?;
    let mut inner = selected.expect("one row matched");
    let (table, eval) = (&table, &eval);
    for &column in plumb_syntax::ast::row_columns(&var.text, [body.as_ref()]).difference(&keys) {
        inner.defer(
            format!("{}[{column}]", var.text),
            ev.cx.uncertain_interpolations.clone(),
            move || table_cell(ev, table, row, column, eval),
        );
    }
    eval(ev, body, &inner)
}

pub(super) fn table_fold<'a, T: Field>(
    ev: &Ev<'a>,
    op: &str,
    var: &str,
    over: &Expr,
    body: &Expr,
    env: &Env<T>,
    eval: impl Fn(&Ev<'a>, &Expr, &Env<T>) -> EvalResult<T>,
) -> EvalResult<T> {
    let product = op == "prod";
    let mut errors = GuardScan::new(ev.cx.guard_scan());
    let mut acc: Option<T> = None;
    let mut incomplete = None;
    let mut combine = |term: EvalResult<T>| -> EvalResult<()> {
        match term {
            Ok(term) => {
                acc = Some(match acc.take() {
                    None => term,
                    Some(prev) if product => prev.mul(&term).ok_or_else(domain)?,
                    Some(prev) => prev.add(&term).ok_or_else(domain)?,
                });
            }
            Err(error @ (EvalError::AxisMismatch(_) | EvalError::Domain(_))) => return Err(error),
            Err(error) if ev.cx.guard_scan() => errors.record(error),
            Err(error) => {
                incomplete.get_or_insert(error);
            }
        }
        Ok(())
    };
    if let Some((lo, hi)) = over.positional_range() {
        let lo = eval(ev, lo, env).map_err(range_bound_error)?;
        let hi = eval(ev, hi, env).map_err(range_bound_error)?;
        let (lo, count) = integer_range(integer_value(&lo).as_ref(), integer_value(&hi).as_ref())?;
        let mut inner = env.clone();
        inner.clear_row(var);
        for offset in 0..count {
            charge_table_row(ev)?;
            inner.insert(
                var.to_string(),
                lift(Real::Exact(&lo + q_int(offset as i128)))?,
            );
            combine(eval(ev, body, &inner))?;
        }
    } else {
        let table = table(ev, over)?;
        let columns = plumb_syntax::ast::row_columns(var, [body]);
        visit_rows(ev, &table, (var, &columns), env, &eval, |_, inner| {
            combine(eval(ev, body, &inner))
        })?;
    }
    if let Some(error) = incomplete {
        return Err(error);
    }
    errors.finish(match acc {
        Some(value) => Ok(value),
        None => lift(Real::int(i128::from(op == "prod"))),
    })
}

fn range_bound_error(error: EvalError) -> EvalError {
    if matches!(&error, EvalError::Unbound(detail) if detail.contains("`inf`")) {
        return EvalError::Domain("range bounds must be finite".into());
    }
    error
}

pub(super) fn range_bounds(over: &Expr) -> Option<(&Expr, &Expr)> {
    let ExprKind::Call { callee, args } = &over.kind else {
        return None;
    };
    let [lo, hi] = args.as_slice() else {
        return None;
    };
    (callee.builtin_ref() == Some("range")).then_some((&lo.value, &hi.value))
}

pub(super) fn graph_quad_tolerance() -> QuadTolerance {
    QuadTolerance {
        abs: q_zero(),
        rel: q_rat(1, 1 << 40),
    }
}

pub(super) fn box_quadrature(
    cx: &Ctx<'_>,
    (a, b): (&Real, &Real),
    tolerance: &QuadTolerance,
    scalar: impl Fn(Interval) -> EvalResult<Interval>,
    jet: impl Fn(Jet6) -> EvalResult<Jet6>,
) -> EvalResult<(Real, bool)> {
    cx.read_history()?;
    if b.sub(a).iv().is_zero() {
        return Ok((Real::int(0), true));
    }
    let (a, b) = (a.iv(), b.iv());
    let span = b.sub(&a);
    let steps = &cx.steps;
    let start = steps.get();
    let mut cost = None;
    let mut settled = true;
    let failure = RefCell::new(None);
    let sum = match crate::num::quadrature_unit(
        tolerance,
        |t| quadrature_sample(scalar(a.interpolate(&b, &t)), &failure),
        |t| {
            let mut x = Jet6::constant(a.interpolate(&b, &t));
            x.c[1] = span.clone();
            quadrature_sample(jet(x), &failure)
        },
        |k| {
            let cost = cost.get_or_insert_with(|| (steps.get() - start).div_ceil(8).max(1));
            settled = steps.get() + 2 * k as u64 * *cost <= cx.step_limit / 2;
            settled
        },
        iv_add,
    ) {
        Ok(sum) => sum,
        Err(crate::num::QuadratureFailure::InconsistentEnclosure) => {
            return Err(EvalError::Domain(
                crate::num::QuadratureFailure::INCONSISTENT_DETAIL.into(),
            ));
        }
        Err(crate::num::QuadratureFailure::Undefined) => {
            return Err(failure.into_inner().unwrap_or_else(|| {
                if steps.get() >= cx.step_limit {
                    EvalError::WorkLimit(cx.steps_exhausted())
                } else {
                    EvalError::PartialDomain(
                        "quadrature: integrand is not defined over its integration domain".into(),
                    )
                }
            }));
        }
    };
    Ok((Real::from_interval(iv_mul(&sum, &span)), settled))
}

fn quadrature_sample<T>(sample: EvalResult<T>, failure: &RefCell<Option<EvalError>>) -> Option<T> {
    match sample {
        Ok(value) => Some(value),
        Err(error @ EvalError::AxisMismatch(_)) => {
            failure.replace(Some(error));
            None
        }
        Err(
            error @ (EvalError::DefGuard(_)
            | EvalError::Domain(_)
            | EvalError::Unresolved(_)
            | EvalError::Unsupported(_)),
        ) => {
            let mut failure = failure.borrow_mut();
            if matches!(
                *failure,
                None | Some(EvalError::Failed(_) | EvalError::WorkLimit(_))
            ) || (!matches!(*failure, Some(EvalError::AxisMismatch(_)))
                && matches!(error, EvalError::Domain(_) | EvalError::Unsupported(_)))
            {
                *failure = Some(error);
            }
            None
        }
        Err(error @ (EvalError::Failed(_) | EvalError::WorkLimit(_))) => {
            failure.borrow_mut().get_or_insert(error);
            None
        }
        Err(_) => None,
    }
}

/// While a certified root's slope is evaluated, an integral whose integrand reads the root
/// differentiates under the integral sign. `None` leaves the integral to ordinary quadrature.
pub(super) fn root_slope_integral<T: Field>(
    cx: &Ctx<'_>,
    var: &str,
    limits: (Option<Real>, Option<Real>),
    env: &Env<T>,
    eval: impl Fn(&Env<T>) -> EvalResult<T>,
) -> Option<EvalResult<T>> {
    if !cx.differentiating_root.get() || !T::smooth() {
        return None;
    }
    let (Some(a), Some(b)) = limits else {
        return Some(Err(EvalError::Unsupported(
            crate::num::LEIBNIZ_MOVING_LIMIT.into(),
        )));
    };
    // Rebinding cannot tell whether a deferred let carries a derivative until the let is read.
    (!env.delayed.is_empty() || env.map(Field::rebind::<V>).is_none()).then(|| {
        cx.root_slope_used_quadrature.set(true);
        let before_steps = cx.steps.get();
        let panel_calls = Cell::new(0u64);
        let result = T::leibniz(&a.iv(), &b.iv(), |t| {
            panel_calls.set(panel_calls.get() + 1);
            let mut local = env.clone();
            local.insert(var.to_string(), t);
            let saved = cx.steps.replace(0);
            let out = eval(&local);
            cx.steps.set(saved);
            out
        })
        .unwrap_or_else(|| Err(domain()));
        cx.steps.set(before_steps.saturating_add(panel_calls.get()));
        if cx.steps.get() > cx.step_limit {
            return Err(cx.work_limit(cx.steps_exhausted()));
        }
        result
    })
}

pub(super) fn root_value<T: Field>(
    cx: &Ctx<'_>,
    var: &str,
    limits: (&T, &T),
    env: &Env<T>,
    uncertain_parameters: impl FnOnce() -> bool,
    residual: impl Fn(&Env<V>) -> EvalResult<V>,
    derivative: impl Fn(&Env<BJet>) -> EvalResult<BJet>,
) -> EvalResult<T> {
    cx.read_history()?;
    let unsupported =
        || EvalError::Domain("certified_root needs scalar brackets and parameters".into());
    if T::smooth() {
        return Err(EvalError::Domain(
            "derivatives of certified roots are unsupported".into(),
        ));
    }
    let lo = limits.0.constant().ok_or_else(unsupported)?.iv();
    let hi = limits.1.constant().ok_or_else(unsupported)?.iv();
    let scalar = env.map(Field::rebind).ok_or_else(unsupported)?;
    let jets = env.map(Field::rebind).ok_or_else(unsupported)?;
    let integrals = cx.graph_integrals.empty_like();
    let before_root_steps = cx.steps.get();
    let root_samples = Cell::new(0u64);
    let sample = |x| {
        root_samples.set(root_samples.get() + 1);
        let mut local = scalar.clone();
        local.insert(var.to_owned(), V::new(Real::from_interval(x)));
        let outer = cx.root_integrals.replace(Some(integrals.clone()));
        let saved_steps = cx.steps.replace(0);
        let value = residual(&local);
        cx.steps.set(saved_steps);
        cx.root_integrals.replace(outer);
        value.and_then(V::into_real).map(|value| value.iv())
    };
    let sampled = Cell::new(false);
    let invalid_residual = RefCell::new(None);
    let record = |error, replace| {
        let mut invalid = invalid_residual.borrow_mut();
        if invalid.is_none()
            || matches!(error, EvalError::AxisMismatch(_))
            || (replace && !matches!(*invalid, Some(EvalError::AxisMismatch(_))))
        {
            *invalid = Some(error);
        }
    };
    let root = crate::num::certified_root(
        &lo,
        &hi,
        |x| {
            sampled.set(true);
            match sample(x) {
                Ok(value) => Some(value),
                Err(
                    error @ (EvalError::AxisMismatch(_)
                    | EvalError::Domain(_)
                    | EvalError::DefGuard(_)),
                ) => {
                    record(error, true);
                    None
                }
                Err(error @ (EvalError::WorkLimit(_) | EvalError::Unsupported(_))) => {
                    record(error, false);
                    None
                }
                Err(_) => None,
            }
        },
        |x| {
            let mut local = jets.clone();
            local.insert(var.to_owned(), BJet::new(Jet6::var(x)));
            let outer = cx.root_slope_used_quadrature.replace(false);
            let result = derivative(&local);
            let used_quadrature = cx.root_slope_used_quadrature.replace(outer);
            match result {
                Ok(value) => {
                    let jet = value.scalar()?;
                    Some(crate::num::RootSlope {
                        first: jet.c[1].clone(),
                        second: used_quadrature.then(|| jet.c[2].mul(&Interval::from_int(2))),
                    })
                }
                Err(
                    error @ (EvalError::AxisMismatch(_)
                    | EvalError::DefGuard(_)
                    | EvalError::Domain(_)
                    | EvalError::Unresolved(_)
                    | EvalError::WorkLimit(_)
                    | EvalError::Unsupported(_)),
                ) => {
                    let replace = matches!(error, EvalError::Domain(_));
                    record(error, replace);
                    None
                }
                Err(_) => None,
            }
        },
    )
    .map_err(|e| {
        let invalid = invalid_residual.into_inner();
        if let Some(error @ EvalError::AxisMismatch(_)) = invalid {
            return error;
        }
        if let crate::num::RootFailure::Domain(e) = e {
            return EvalError::Domain(format!("certified_root: {e}"));
        }
        if let Some(error) = invalid {
            return error;
        }
        // Derivative certification can fail before the first residual sample.
        if !sampled.get()
            && lo.hi < hi.lo
            && let Err(
                error
                @ (EvalError::AxisMismatch(_) | EvalError::Domain(_) | EvalError::DefGuard(_)),
            ) = sample(Interval::new(lo.lo.clone(), hi.hi.clone()))
        {
            return error;
        }
        match e {
            crate::num::RootFailure::WorkLimit => {
                EvalError::WorkLimit(crate::num::ROOT_WORK_LIMIT_DETAIL.into())
            }
            crate::num::RootFailure::Domain(e) => EvalError::Domain(format!("certified_root: {e}")),
            crate::num::RootFailure::Uncertified(e) => {
                let detail = format!("certified_root: {e}");
                // Parameter widths affect the error classification only. Reading them on a successful
                // solve would prevent reuse of a root whose residual and bracket need only local bindings.
                if uncertain_parameters() || !lo.is_point() || !hi.is_point() || env.has_interval()
                {
                    EvalError::Unresolved(detail)
                } else {
                    EvalError::Domain(detail)
                }
            }
        }
    });
    cx.steps.set(
        before_root_steps
            .max(cx.steps.get())
            .saturating_add(root_samples.get()),
    );
    if cx.steps.get() > cx.step_limit {
        return Err(cx.work_limit(cx.steps_exhausted()));
    }
    lift(Real::from_interval(root?))
}

// Cancel a literal radian factor before lifting a coefficient to an interval or jet.
pub(super) fn radian_literal<T: Field>(
    units: &Units,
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
        Some(
            q_from_decimal(value)?
                * unit_scale(units, unit)?.ratio(&unit_symbol_scale(units, "rad")?)?,
        )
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

pub(super) fn and3(a: Option<bool>, b: Option<bool>) -> Option<bool> {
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

#[doc(hidden)]
pub trait Field: Clone + 'static {
    fn array(_items: Vec<Self>) -> Option<Self> {
        None
    }
    fn items(&self) -> Option<&[Self]> {
        None
    }
    fn zip_array(&self, rhs: &Self, f: fn(&Self, &Self) -> Option<Self>) -> Option<Self> {
        let (a, b) = (self.items()?, rhs.items()?);
        if a.len() != b.len() {
            return None;
        }
        Self::array(
            a.iter()
                .zip(b)
                .map(|(a, b)| f(a, b))
                .collect::<Option<_>>()?,
        )
    }
    fn map_array(&self, f: impl Fn(&Self) -> Option<Self>) -> Option<Self> {
        Self::array(self.items()?.iter().map(f).collect::<Option<_>>()?)
    }
    fn rebind<T: Field>(&self) -> Option<T> {
        match self.items() {
            Some(items) => T::array(items.iter().map(Self::rebind).collect::<Option<_>>()?),
            None => T::lift(&self.constant()?),
        }
    }
    fn has_interval(&self) -> bool {
        match self.items() {
            Some(items) => items.iter().any(Self::has_interval),
            None => self.guard_range().is_some_and(|r| !r.iv().is_point()),
        }
    }
    fn lift(x: &Real) -> Option<Self>;
    fn constant(&self) -> Option<Real>;
    fn add(&self, o: &Self) -> Option<Self>;
    fn sub(&self, o: &Self) -> Option<Self>;
    fn mul(&self, o: &Self) -> Option<Self>;
    fn div(&self, o: &Self) -> Option<Self>;
    fn neg(&self) -> Option<Self>;
    fn pow_int(&self, n: i32) -> Option<Self>;
    fn pow_rat(&self, num: i64, den: i64) -> Option<Self>;
    fn pow_general(&self, exponent: &Self) -> Option<Self> {
        self.ln()?.mul(exponent)?.exp()
    }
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
    fn extreme(&self, other: &Self, max: bool) -> Option<Self> {
        let (a, b) = (self.constant()?, other.constant()?);
        Self::lift(&if max { a.max(&b) } else { a.min(&b) })
    }
    fn exp(&self) -> Option<Self>;
    fn ln(&self) -> Option<Self>;
    fn key(&self) -> Option<&str> {
        None
    }
    fn with_key(self, _key: String) -> Self {
        self
    }
    fn recall(_memo: &RefCell<BTreeMap<String, V>>, _key: &str) -> Option<Self> {
        None
    }
    fn remember(&self, _memo: &RefCell<BTreeMap<String, V>>, _key: String) {}
    /// Calls of a prediction evaluator that read no parameter value, kept for the context.
    fn stable_definitions<'c>(_cx: &'c Ctx<'_>) -> Option<&'c RefCell<BTreeMap<String, Self>>> {
        None
    }
    fn stable_argument(&self) -> Option<String> {
        Some(q_canonical(self.constant()?.exact()?))
    }
    fn as_mpoly(&self) -> Option<MPoly> {
        MPoly::lift(&self.constant()?)
    }
    fn from_mpoly(m: MPoly) -> Option<Self> {
        Self::lift(&m.constant()?)
    }
    fn taylor(&self) -> Option<&TaylorModel> {
        None
    }
    fn from_taylor(_model: TaylorModel) -> Option<Self> {
        None
    }
    /// The value at the centre of the parameter box.
    fn center(&self) -> Option<Self> {
        Some(self.clone())
    }
    /// Differentiates under the integral sign; `integrand` evaluates the body at a value of the
    /// integration variable. Only Taylor jets carry a variable to differentiate in.
    fn leibniz(
        _lo: &Interval,
        _hi: &Interval,
        _integrand: impl Fn(Self) -> EvalResult<Self>,
    ) -> Option<EvalResult<Self>> {
        None
    }
}

pub(super) fn divide<T: Field>(a: &T, b: &T) -> EvalResult<T> {
    a.div(b).ok_or_else(|| {
        if let Some(value) = b.guard_range() {
            let range = value.iv();
            if range.is_zero() {
                return EvalError::Domain("division by zero".into());
            }
            if range.contains_zero() {
                return EvalError::PartialDomain("divisor enclosure contains zero".into());
            }
        }
        domain()
    })
}

#[doc(hidden)]
pub fn power<T: Field>(base: &T, exponent: &T) -> EvalResult<T> {
    let constant = exponent.constant();
    let q = constant.as_ref().and_then(Real::exact);
    let error = || {
        if let (Some(base), Some(exponent)) = (base.guard_range(), exponent.guard_range())
            && let Err(error) = structured::power_domain(&base.iv(), &exponent.iv())
        {
            return error.into();
        }
        EvalError::PartialDomain(format!(
            "power: base {} outside certified domain for exponent {}",
            base.guard_range()
                .as_ref()
                .map(|x| real_value(x).to_string())
                .unwrap_or_else(|| "unknown".into()),
            exponent
                .guard_range()
                .as_ref()
                .map(|x| real_value(x).to_string())
                .unwrap_or_else(|| "unknown".into())
        ))
    };
    if let Some(q) = q
        && let (Some(n), Some(d)) = (q.numer().to_i32(), q.denom().to_u32())
        && n.unsigned_abs() <= MAX_EXPONENT
        && d <= MAX_EXPONENT
    {
        return if d == 1 {
            base.pow_int(n)
        } else {
            base.pow_rat(n.into(), d.into())
        }
        .ok_or_else(error);
    }
    let range = base.guard_range().ok_or_else(error)?;
    if !range.lo().is_negative() {
        return base.pow_general(exponent).ok_or_else(error);
    }
    if let Some(q) = q
        && range.hi().is_negative()
        && q.denom().bit(0)
    {
        let magnitude = base
            .neg()
            .and_then(|x| x.pow_general(exponent))
            .ok_or_else(error)?;
        return if q.numer().bit(0) {
            magnitude.neg().ok_or_else(error)
        } else {
            Ok(magnitude)
        };
    }
    Err(error())
}

/// A real value; `key` names a pure call with exact arguments, so equal keys denote equal values.
#[derive(Debug, Clone)]
#[doc(hidden)]
pub struct V {
    value: Value,
    key: Option<String>,
}

#[derive(Debug, Clone)]
enum Value {
    Scalar(Real),
    Array(Rc<[V]>),
}

impl V {
    #[doc(hidden)]
    pub fn new(x: Real) -> Self {
        Self {
            value: Value::Scalar(x),
            key: None,
        }
    }

    pub(super) fn scalar(&self) -> Option<&Real> {
        match &self.value {
            Value::Scalar(x) => Some(x),
            Value::Array(_) => None,
        }
    }

    #[doc(hidden)]
    pub fn into_real(self) -> EvalResult<Real> {
        match self.value {
            Value::Scalar(x) => Ok(x),
            Value::Array(_) => Err("expected a scalar, found a vector or matrix".into()),
        }
    }
}

impl Field for V {
    fn array(items: Vec<Self>) -> Option<Self> {
        Some(Self {
            value: Value::Array(items.into()),
            key: None,
        })
    }
    fn items(&self) -> Option<&[Self]> {
        match &self.value {
            Value::Scalar(_) => None,
            Value::Array(items) => Some(items),
        }
    }
    fn hull(&self, b: &Self) -> Option<Self> {
        match (self.scalar(), b.scalar()) {
            (Some(a), Some(b)) => Some(V::new(Real::from_interval(a.iv().hull(&b.iv())))),
            _ => self.zip_array(b, Self::hull),
        }
    }
    fn lift(x: &Real) -> Option<Self> {
        Some(V::new(x.clone()))
    }
    fn constant(&self) -> Option<Real> {
        self.scalar().cloned()
    }
    fn add(&self, o: &Self) -> Option<Self> {
        match (self.scalar(), o.scalar()) {
            (Some(a), Some(b)) => Some(V::new(a.add(b))),
            _ => self.zip_array(o, Self::add),
        }
    }
    fn sub(&self, o: &Self) -> Option<Self> {
        match (self.scalar(), o.scalar()) {
            (Some(a), Some(b)) => Some(V::new(a.sub(b))),
            _ => self.zip_array(o, Self::sub),
        }
    }
    fn mul(&self, o: &Self) -> Option<Self> {
        match (self.scalar(), o.scalar()) {
            (Some(a), Some(b)) => Some(V::new(a.mul(b))),
            (Some(_), None) => o.map_array(|item| self.mul(item)),
            (None, Some(_)) => self.map_array(|item| item.mul(o)),
            (None, None) => None,
        }
    }
    fn div(&self, o: &Self) -> Option<Self> {
        let b = o.scalar()?;
        match self.scalar() {
            Some(a) => a.div(b).map(V::new),
            None => self.map_array(|item| item.div(o)),
        }
    }
    fn neg(&self) -> Option<Self> {
        match self.scalar() {
            Some(x) => Some(V::new(x.neg())),
            None => self.map_array(Self::neg),
        }
    }
    fn pow_int(&self, n: i32) -> Option<Self> {
        self.scalar()?.pow_int(n).map(V::new)
    }
    fn pow_rat(&self, num: i64, den: i64) -> Option<Self> {
        self.scalar()?.pow_rat(num, den).map(V::new)
    }
    fn pow_general(&self, exponent: &Self) -> Option<Self> {
        let value = self.scalar()?.iv().pow_interval(&exponent.scalar()?.iv())?;
        Some(Self::new(Real::from_interval(value)))
    }
    fn exp(&self) -> Option<Self> {
        self.scalar()?.exp().map(V::new)
    }
    fn ln(&self) -> Option<Self> {
        self.scalar()?.ln().map(V::new)
    }
    fn key(&self) -> Option<&str> {
        self.key.as_deref()
    }
    fn with_key(mut self, key: String) -> Self {
        self.key = Some(key);
        self
    }
    fn recall(memo: &RefCell<BTreeMap<String, V>>, key: &str) -> Option<Self> {
        memo.borrow().get(key).cloned()
    }
    fn remember(&self, memo: &RefCell<BTreeMap<String, V>>, key: String) {
        bounded_insert(memo, key, self.clone());
    }
    fn stable_definitions<'c>(cx: &'c Ctx<'_>) -> Option<&'c RefCell<BTreeMap<String, Self>>> {
        Some(&cx.stable_memo)
    }
    fn stable_argument(&self) -> Option<String> {
        match self.scalar()? {
            Real::Exact(q) => Some(q_canonical(q)),
            Real::Approx(iv) if self.key.is_none() => {
                Some(format!("[{},{}]", q_canonical(&iv.lo), q_canonical(&iv.hi)))
            }
            _ => None,
        }
    }
}

/// Taylor jets are evaluated boxed: a `Jet6` held by value in every recursive frame would exhaust a
/// small thread stack long before the nesting limit.
#[derive(Clone)]
#[doc(hidden)]
pub enum BJet {
    Scalar(Box<Jet6>),
    Array(Rc<[Self]>),
}

impl BJet {
    pub(super) fn new(value: Jet6) -> Self {
        Self::Scalar(Box::new(value))
    }

    fn scalar(&self) -> Option<&Jet6> {
        match self {
            Self::Scalar(value) => Some(value),
            Self::Array(_) => None,
        }
    }

    pub(super) fn into_scalar(self) -> Option<Jet6> {
        match self {
            Self::Scalar(value) => Some(*value),
            Self::Array(_) => None,
        }
    }
}

impl Field for BJet {
    fn array(items: Vec<Self>) -> Option<Self> {
        Some(Self::Array(items.into()))
    }
    fn items(&self) -> Option<&[Self]> {
        match self {
            Self::Scalar(_) => None,
            Self::Array(items) => Some(items),
        }
    }
    fn abs(&self) -> Option<Self> {
        self.scalar()?.abs().map(Self::new)
    }
    fn guard_range(&self) -> Option<Real> {
        Some(Real::from_interval(self.scalar()?.c[0].clone()))
    }
    fn smooth() -> bool {
        true
    }
    fn elementary(&self, op: Elementary) -> Option<Self> {
        op.jet(self.scalar()?).map(Self::new)
    }
    fn lift(x: &Real) -> Option<Self> {
        Some(Self::new(Jet6::constant(x.iv())))
    }
    fn constant(&self) -> Option<Real> {
        let value = self.scalar()?;
        value.c[1..]
            .iter()
            .all(Interval::is_zero)
            .then(|| Real::from_interval(value.c[0].clone()))
    }
    fn add(&self, o: &Self) -> Option<Self> {
        match (self.scalar(), o.scalar()) {
            (Some(a), Some(b)) => Some(Self::new(a.add(b))),
            _ => self.zip_array(o, Self::add),
        }
    }
    fn sub(&self, o: &Self) -> Option<Self> {
        match (self.scalar(), o.scalar()) {
            (Some(a), Some(b)) => Some(Self::new(a.sub(b))),
            _ => self.zip_array(o, Self::sub),
        }
    }
    fn mul(&self, o: &Self) -> Option<Self> {
        match (self.scalar(), o.scalar()) {
            (Some(a), Some(b)) => Some(Self::new(a.mul(b))),
            (Some(_), None) => o.map_array(|item| self.mul(item)),
            (None, Some(_)) => self.map_array(|item| item.mul(o)),
            (None, None) => None,
        }
    }
    fn div(&self, o: &Self) -> Option<Self> {
        let b = o.scalar()?;
        match self.scalar() {
            Some(a) => a.div(b).map(Self::new),
            None => self.map_array(|item| item.div(o)),
        }
    }
    fn neg(&self) -> Option<Self> {
        match self.scalar() {
            Some(a) => Some(Self::new(a.neg())),
            None => self.map_array(Self::neg),
        }
    }
    fn pow_int(&self, n: i32) -> Option<Self> {
        self.scalar()?.pow_int(n).map(Self::new)
    }
    fn pow_rat(&self, num: i64, den: i64) -> Option<Self> {
        self.scalar()?.pow_rat(num, den).map(Self::new)
    }
    fn leibniz(
        lo: &Interval,
        hi: &Interval,
        integrand: impl Fn(Self) -> EvalResult<Self>,
    ) -> Option<EvalResult<Self>> {
        let failure = RefCell::new(None);
        let vector = Cell::new(false);
        let jet = crate::num::leibniz_jet(
            lo,
            hi,
            |t| {
                let sample = integrand(Self::new(Jet6::constant(t)));
                let jet = quadrature_sample(sample, &failure)?.into_scalar();
                vector.set(jet.is_none());
                jet
            },
            // Midpoint terms only tighten the panel enclosure, so their failures are not reported.
            |t| integrand(Self::new(t)).ok()?.into_scalar(),
        );
        Some(match jet {
            Ok(jet) => Ok(Self::new(jet)),
            Err(crate::num::QuadratureFailure::InconsistentEnclosure) => Err(EvalError::Domain(
                crate::num::QuadratureFailure::INCONSISTENT_DETAIL.into(),
            )),
            Err(crate::num::QuadratureFailure::Undefined) => {
                Err(failure.into_inner().unwrap_or_else(|| {
                    if vector.get() {
                        "certified_root needs a scalar integrand".into()
                    } else if crate::num::root_work_spent() {
                        EvalError::WorkLimit(crate::num::ROOT_WORK_LIMIT_DETAIL.into())
                    } else {
                        domain()
                    }
                }))
            }
        })
    }
    fn recall(memo: &RefCell<BTreeMap<String, V>>, key: &str) -> Option<Self> {
        let memo_key = format!("jet:{key}");
        memo.borrow().get(&memo_key)?.rebind()
    }
    fn remember(&self, memo: &RefCell<BTreeMap<String, V>>, key: String) {
        if let Some(value) = self.rebind::<V>() {
            bounded_insert(memo, format!("jet:{key}"), value);
        }
    }
    fn pow_general(&self, exponent: &Self) -> Option<Self> {
        if let Some(p) = exponent.constant() {
            return self.scalar()?.pow_constant(&p.iv()).map(Self::new);
        }
        self.ln()?.mul(exponent)?.exp()
    }
    fn exp(&self) -> Option<Self> {
        self.scalar()?.try_exp().map(Self::new)
    }
    fn ln(&self) -> Option<Self> {
        self.scalar()?.ln().map(Self::new)
    }
}

/// Taylor models over the normalized parameter box. A non-constant model has no `constant()`:
/// other domains receive its range enclosure through `rebind`.
#[derive(Clone, Debug)]
#[doc(hidden)]
pub enum Tm {
    Scalar(Box<TaylorModel>),
    Array(Rc<[Self]>),
}

impl Tm {
    #[doc(hidden)]
    pub fn new(value: TaylorModel) -> Self {
        Self::Scalar(Box::new(value))
    }

    #[doc(hidden)]
    pub fn scalar(&self) -> Option<&TaylorModel> {
        match self {
            Self::Scalar(value) => Some(value),
            Self::Array(_) => None,
        }
    }

    fn map(&self, f: impl FnOnce(&TaylorModel) -> Option<TaylorModel>) -> Option<Self> {
        f(self.scalar()?).map(Self::new)
    }
}

impl Field for Tm {
    fn array(items: Vec<Self>) -> Option<Self> {
        Some(Self::Array(items.into()))
    }
    fn items(&self) -> Option<&[Self]> {
        match self {
            Self::Scalar(_) => None,
            Self::Array(items) => Some(items),
        }
    }
    fn rebind<T: Field>(&self) -> Option<T> {
        match self {
            Self::Scalar(value) => T::lift(&Real::from_interval(value.range())),
            Self::Array(items) => T::array(items.iter().map(Self::rebind).collect::<Option<_>>()?),
        }
    }
    fn lift(x: &Real) -> Option<Self> {
        Some(Self::new(TaylorModel::constant(&x.iv())))
    }
    fn constant(&self) -> Option<Real> {
        let value = self.scalar()?;
        value
            .is_constant()
            .then(|| Real::from_interval(value.range()))
    }
    fn guard_range(&self) -> Option<Real> {
        Some(Real::from_interval(self.scalar()?.range()))
    }
    fn taylor(&self) -> Option<&TaylorModel> {
        self.scalar()
    }
    fn from_taylor(model: TaylorModel) -> Option<Self> {
        Some(Self::new(model))
    }
    fn stable_definitions<'c>(cx: &'c Ctx<'_>) -> Option<&'c RefCell<BTreeMap<String, Self>>> {
        Some(&cx.stable_models)
    }
    fn stable_argument(&self) -> Option<String> {
        use std::fmt::Write as _;

        let value = self.scalar()?;
        let error = value.remainder();
        let mut key = format!(
            "{}:[{},{}]",
            value.order(),
            q_canonical(&error.lo),
            q_canonical(&error.hi),
        );
        for (powers, coefficient) in value.terms() {
            write!(&mut key, "{powers:?}={};", q_canonical(coefficient)).expect("writing a String");
        }
        Some(key)
    }
    fn center(&self) -> Option<Self> {
        match self {
            Self::Scalar(value) => Some(Self::new(TaylorModel::constant(&value.evaluate(&[])))),
            Self::Array(items) => {
                Self::array(items.iter().map(Self::center).collect::<Option<_>>()?)
            }
        }
    }
    fn hull(&self, other: &Self) -> Option<Self> {
        match (self.scalar(), other.scalar()) {
            (Some(a), Some(b)) => Some(Self::new(TaylorModel::constant(
                &a.range().hull(&b.range()),
            ))),
            _ => self.zip_array(other, Self::hull),
        }
    }
    fn abs(&self) -> Option<Self> {
        let value = self.scalar()?;
        let range = value.range();
        if !range.lo.is_negative() {
            Some(self.clone())
        } else if !range.hi.is_positive() {
            self.neg()
        } else {
            Self::lift(&Real::from_interval(range.abs()))
        }
    }
    fn extreme(&self, other: &Self, max: bool) -> Option<Self> {
        let (a, b) = (self.scalar()?.range(), other.scalar()?.range());
        let (low, high) = if a.hi <= b.lo {
            (self, other)
        } else if b.hi <= a.lo {
            (other, self)
        } else {
            let range = if max { a.max(&b) } else { a.min(&b) };
            return Self::lift(&Real::from_interval(range));
        };
        Some(if max { high } else { low }.clone())
    }
    fn elementary(&self, op: Elementary) -> Option<Self> {
        self.map(|x| x.compose(|j| op.jet(j)))
    }
    fn add(&self, o: &Self) -> Option<Self> {
        match (self.scalar(), o.scalar()) {
            (Some(a), Some(b)) => Some(Self::new(a.add(b))),
            _ => self.zip_array(o, Self::add),
        }
    }
    fn sub(&self, o: &Self) -> Option<Self> {
        match (self.scalar(), o.scalar()) {
            (Some(a), Some(b)) => Some(Self::new(a.sub(b))),
            _ => self.zip_array(o, Self::sub),
        }
    }
    fn mul(&self, o: &Self) -> Option<Self> {
        match (self.scalar(), o.scalar()) {
            (Some(a), Some(b)) => Some(Self::new(a.mul(b))),
            (Some(_), None) => o.map_array(|item| self.mul(item)),
            (None, Some(_)) => self.map_array(|item| item.mul(o)),
            (None, None) => None,
        }
    }
    fn div(&self, o: &Self) -> Option<Self> {
        let b = o.scalar()?;
        match self.scalar() {
            Some(a) => a.div(b).map(Self::new),
            None => self.map_array(|item| item.div(o)),
        }
    }
    fn neg(&self) -> Option<Self> {
        match self.scalar() {
            Some(a) => Some(Self::new(a.neg())),
            None => self.map_array(Self::neg),
        }
    }
    fn pow_int(&self, n: i32) -> Option<Self> {
        self.map(|x| x.pow_int(n))
    }
    fn pow_rat(&self, num: i64, den: i64) -> Option<Self> {
        self.map(|x| x.pow_rat(num, den))
    }
    fn pow_general(&self, exponent: &Self) -> Option<Self> {
        if let Some(p) = exponent.constant() {
            return self.map(|x| x.pow_constant(&p.iv()));
        }
        self.ln()?.mul(exponent)?.exp()
    }
    fn exp(&self) -> Option<Self> {
        self.map(TaylorModel::exp)
    }
    fn ln(&self) -> Option<Self> {
        self.map(TaylorModel::ln)
    }
}

type Monomial = Vec<(u64, u32)>;

/// Exact multivariate polynomial over integration variables (keyed by fresh ids, so nested integrals
/// never confuse an inner binder with an outer one); integrals of polynomial integrands are exact.
/// Every term carries the same power of pi, the second field, so its coefficients stay rational.
#[derive(Debug, Clone)]
#[doc(hidden)]
pub struct MPoly(pub BTreeMap<Monomial, Q>, pub i32);

impl MPoly {
    pub(super) fn var(id: u64) -> Self {
        MPoly(BTreeMap::from([(vec![(id, 1)], q_one())]), 0)
    }

    /// A variable standing for the rational coefficient of `pi^pi_pow`.
    pub(super) fn var_pi(id: u64, pi_pow: i32) -> Self {
        MPoly(BTreeMap::from([(vec![(id, 1)], q_one())]), pi_pow)
    }

    /// The power of pi of the value, `None` for zero, which has every power.
    pub(super) fn pi_pow(&self) -> Option<i32> {
        (!self.0.is_empty()).then_some(self.1)
    }

    fn from_terms(terms: impl IntoIterator<Item = (Monomial, Q)>, pi_pow: i32) -> Option<Self> {
        let mut out: BTreeMap<Monomial, Q> = BTreeMap::new();
        for (m, c) in terms {
            if c.is_zero() {
                continue;
            }
            let slot = out.entry(m).or_insert_with(q_zero);
            *slot += c;
        }
        out.retain(|_, c| !c.is_zero());
        (out.len() <= MAX_POLY_TERMS).then_some(MPoly(out, pi_pow))
    }

    fn mono_mul(a: &Monomial, b: &Monomial) -> Option<Monomial> {
        let mut acc: BTreeMap<u64, u32> = a.iter().copied().collect();
        for &(v, e) in b {
            let slot = acc.entry(v).or_insert(0);
            *slot = slot.checked_add(e).filter(|d| *d <= MAX_POLY_DEGREE)?;
        }
        Some(acc.into_iter().collect())
    }

    pub(super) fn integrate(&self, id: u64, a: &Q, b: &Q) -> Option<MPoly> {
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
    pub(super) fn affine_terms(&self, ids: &[u64]) -> Option<(Q, Vec<Q>)> {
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
        let (q, pi_pow) = x.parts()?;
        MPoly::from_terms([(Vec::new(), q.clone())], pi_pow)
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
        let pi_pow = match (self.pi_pow(), o.pi_pow()) {
            (Some(a), Some(b)) if a != b => return None,
            (a, b) => a.or(b).unwrap_or(0),
        };
        MPoly::from_terms(
            self.0
                .iter()
                .chain(&o.0)
                .map(|(m, c)| (m.clone(), c.clone())),
            pi_pow,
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
        let (d, pi_pow) = d.parts()?;
        if d.is_zero() {
            return None;
        }
        MPoly::from_terms(
            self.0.iter().map(|(m, c)| (m.clone(), c / d)),
            self.1.checked_sub(pi_pow)?,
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
// Expression evaluator (coherent units throughout)
// ---------------------------------------------------------------------------

#[derive(Clone)]
#[doc(hidden)]
pub struct Env<'a, T> {
    pub(super) values: BTreeMap<String, T>,
    uncertain: BTreeMap<String, std::rc::Rc<Cell<u64>>>,
    delayed: BTreeMap<String, std::rc::Rc<Deferred<'a, T>>>,
    observations: BTreeMap<String, T>,
    inline_rows: BTreeMap<String, (String, usize)>,
    free_refinements: BTreeMap<String, T>,
    // Cloned and narrowed scopes share the identity of each lexical binding.
    identities: BTreeMap<String, Rc<()>>,
    lets: BTreeMap<String, CapturedExpr<Self>>,
}

type CapturedExpr<E> = Rc<(Rc<Expr>, E)>;
type RefinedCaptures<E> = BTreeMap<*const (Rc<Expr>, E), Option<CapturedExpr<E>>>;
type CalculusCaptures<E> = BTreeMap<*const (Rc<Expr>, E), CapturedExpr<CalculusLocals>>;

type DeferredCompute<'a, T> = Rc<dyn for<'b> Fn(Option<&Env<'b, T>>) -> EvalResult<T> + 'a>;

struct Deferred<'a, T> {
    compute: DeferredCompute<'a, T>,
    capture: Option<CapturedExpr<Env<'a, T>>>,
    value: std::cell::OnceCell<(EvalResult<T>, bool)>,
    counter: std::rc::Rc<Cell<u64>>,
}

impl<T> Deferred<'_, T> {
    fn get(&self) -> EvalResult<&T> {
        if let Some((value, uncertain)) = self.value.get() {
            if *uncertain {
                self.counter.set(self.counter.get() + 1);
            }
            return value.as_ref().map_err(Clone::clone);
        }
        let (value, _) = self.value.get_or_init(|| {
            let before = self.counter.get();
            let value = (self.compute)(self.capture.as_ref().map(|binding| &binding.1));
            (value, self.counter.get() != before)
        });
        value.as_ref().map_err(Clone::clone)
    }
}

impl<'a, T> Env<'a, T> {
    #[doc(hidden)]
    pub fn new() -> Self {
        Self {
            values: BTreeMap::new(),
            free_refinements: BTreeMap::new(),
            delayed: BTreeMap::new(),
            identities: BTreeMap::new(),
            lets: BTreeMap::new(),
            inline_rows: BTreeMap::new(),
            uncertain: BTreeMap::new(),
            observations: BTreeMap::new(),
        }
    }

    pub(super) fn with_observations(values: impl IntoIterator<Item = (String, T)>) -> Self {
        Self {
            observations: values.into_iter().collect(),
            ..Self::new()
        }
    }

    pub(super) fn insert(&mut self, n: String, v: T) {
        if self.inline_rows.contains_key(&n) {
            self.clear_row(&n);
        }
        self.delayed.remove(&n);
        self.lets.remove(&n);
        self.identities.insert(n.clone(), Rc::new(()));
        self.uncertain.remove(&n);
        self.values.insert(n, v);
    }
    pub(super) fn insert_argument(&mut self, n: String, v: T, uncertain: bool, cx: &Ctx<'_>) {
        self.insert(n.clone(), v);
        if uncertain {
            self.uncertain
                .insert(n, cx.uncertain_interpolations.clone());
        }
    }

    pub(super) fn refined_parameters<'b>(
        &'b self,
        theory: Option<&'b ResolvedTheory>,
    ) -> impl Iterator<Item = (&'b String, &'b T)> {
        self.free_refinements.iter().filter(move |(name, _)| {
            theory.is_some_and(|t| {
                t.params
                    .iter()
                    .any(|param| param.name.text == name.as_str())
            })
        })
    }

    fn refine(&mut self, name: String, value: T)
    where
        T: Clone,
    {
        let mut bindings = vec![(name.clone(), self.identities.get(&name).cloned())];
        let (mut name, mut scope) = (name.as_str(), &*self);
        // Resolve aliases in the scope where each let was bound.
        while let Some(binding) = scope.lets.get(name)
            && let ExprKind::Name(path) = &binding.0.kind
            && !path.declaration
            && let [alias] = path.segments.as_slice()
        {
            (name, scope) = (&alias.text, &binding.1);
            bindings.push((name.to_owned(), scope.identities.get(name).cloned()));
        }
        self.apply_refinements(&bindings, &value, &mut BTreeMap::new());
    }

    fn apply_refinements(
        &mut self,
        bindings: &[(String, Option<Rc<()>>)],
        value: &T,
        captures: &mut RefinedCaptures<Self>,
    ) -> bool
    where
        T: Clone,
    {
        let mut changed = false;
        for (name, identity) in bindings {
            if let Some(identity) = identity {
                if self
                    .identities
                    .get(name)
                    .is_some_and(|id| Rc::ptr_eq(id, identity))
                {
                    self.delayed.remove(name);
                    self.values.insert(name.clone(), value.clone());
                    changed = true;
                }
            } else {
                // A later local can shadow this free name without changing its captured value.
                self.free_refinements.insert(name.clone(), value.clone());
                changed = true;
            }
        }
        for (local, binding) in &mut self.lets {
            let key = Rc::as_ptr(binding);
            let refined = if let Some(refined) = captures.get(&key) {
                refined.clone()
            } else {
                let (expr, scope) = binding.as_ref();
                let mut scope = scope.clone();
                let refined = scope
                    .apply_refinements(bindings, value, captures)
                    .then(|| Rc::new((expr.clone(), scope)));
                captures.insert(key, refined.clone());
                refined
            };
            if let Some(refined) = refined {
                let Some(delayed) = self.delayed.get(local) else {
                    *binding = refined;
                    changed = true;
                    continue;
                };
                let compute = delayed.compute.clone();
                self.delayed.insert(
                    local.clone(),
                    Rc::new(Deferred {
                        counter: delayed.counter.clone(),
                        compute,
                        capture: Some(refined.clone()),
                        value: Default::default(),
                    }),
                );
                *binding = refined;
                changed = true;
            }
        }
        changed
    }

    pub(super) fn defer(
        &mut self,
        n: String,
        counter: Rc<Cell<u64>>,
        f: impl Fn() -> EvalResult<T> + 'a,
    ) {
        self.defer_in(n, counter, Rc::new(move |_| f()), None);
    }

    fn defer_in(
        &mut self,
        n: String,
        counter: Rc<Cell<u64>>,
        compute: DeferredCompute<'a, T>,
        capture: Option<CapturedExpr<Self>>,
    ) {
        self.values.remove(&n);
        self.lets.remove(&n);
        self.identities.insert(n.clone(), Rc::new(()));
        self.uncertain.remove(&n);
        self.clear_row(&n);
        self.delayed.insert(
            n,
            Rc::new(Deferred {
                compute,
                capture,
                counter,
                value: Default::default(),
            }),
        );
    }
    pub(super) fn mark_uncertain(&mut self, name: String, cx: &Ctx) {
        self.uncertain
            .insert(name, cx.uncertain_interpolations.clone());
    }
    fn clear_row(&mut self, n: &str) {
        let prefix = format!("{n}[");
        self.inline_rows.remove(n);
        self.values.retain(|key, _| !key.starts_with(&prefix));
        self.delayed.retain(|key, _| !key.starts_with(&prefix));
        self.uncertain.retain(|key, _| !key.starts_with(&prefix));
        self.lets.retain(|key, _| !key.starts_with(&prefix));
        self.identities.retain(|key, _| !key.starts_with(&prefix));
    }

    pub(super) fn defer_let(
        &mut self,
        name: String,
        value: &Expr,
        captured: &Self,
        counter: Rc<Cell<u64>>,
        compute: impl Fn(&Env<'_, T>) -> EvalResult<T> + 'a,
    ) where
        T: Clone,
    {
        let capture = Rc::new((Rc::new(value.clone()), captured.clone()));
        self.defer_in(
            name.clone(),
            counter,
            Rc::new(move |scope| compute(scope.expect("captured let scope"))),
            Some(capture.clone()),
        );
        self.lets.insert(name, capture);
    }

    fn calculus_locals<'e>(
        &'e self,
        bindings: &mut Vec<(&'e Rc<()>, &'e str, &'e Self)>,
        captures: &mut CalculusCaptures<Self>,
    ) -> CalculusLocals {
        let mut locals = CalculusLocals {
            inline_rows: self.inline_rows.clone(),
            ..Default::default()
        };
        for name in self
            .keys()
            .filter(|name| !self.lets.contains_key(*name))
            .chain(self.lets.keys())
        {
            if let Some(binding) = self.lets.get(name) {
                let key = Rc::as_ptr(binding);
                let captured = if let Some(captured) = captures.get(&key) {
                    captured.clone()
                } else {
                    let (value, scope) = binding.as_ref();
                    let captured =
                        Rc::new((value.clone(), scope.calculus_locals(bindings, captures)));
                    captures.insert(key, captured.clone());
                    captured
                };
                locals.lets.insert(name.clone(), captured);
            } else if let Some(identity) = self.identities.get(name) {
                let index = bindings
                    .iter()
                    .position(|(id, _, _)| Rc::ptr_eq(id, identity))
                    .unwrap_or_else(|| {
                        let index = bindings.len();
                        bindings.push((identity, name, self));
                        index
                    });
                locals.names.insert(name.clone(), format!("@local:{index}"));
            }
        }
        locals
    }

    pub(super) fn has_unavailable_statistic(&self) -> bool {
        self.delayed.values().any(|thunk| {
            matches!(
                thunk.value.get(),
                Some((Err(EvalError::UnavailableStatistic(_)), _))
            )
        })
    }

    fn defer_error(&mut self, name: String, error: EvalError) {
        self.defer(name.clone(), Default::default(), move || Err(error.clone()));
        let _ = self.delayed[&name].get();
    }

    pub(super) fn with_unavailable_statistics(mut self, compare: &ResolvedCompare) -> Self {
        for name in compare.accept_statistic_names() {
            if !self.contains(&name) {
                let detail = format!("comparison statistic `{name}` is unavailable here");
                self.defer_error(name, EvalError::UnavailableStatistic(detail));
            }
        }
        self
    }

    pub(super) fn lookup(&self, n: &str) -> EvalResult<Option<&T>> {
        if let Some(counter) = self.uncertain.get(n) {
            counter.set(counter.get() + 1);
        }
        match self.delayed.get(n) {
            Some(thunk) => thunk.get().map(Some),
            None => Ok(self.values.get(n).or_else(|| self.free_refinements.get(n))),
        }
    }
    pub(super) fn certain(&self) -> bool {
        self.uncertain.is_empty()
    }

    pub(super) fn get(&self, n: &str) -> Option<&T> {
        self.lookup(n).ok().flatten()
    }
    pub(super) fn contains(&self, name: &str) -> bool {
        self.values.contains_key(name)
            || self.delayed.contains_key(name)
            || self.free_refinements.contains_key(name)
    }

    pub(super) fn keys(&self) -> impl Iterator<Item = &String> {
        self.values.keys().chain(self.delayed.keys()).chain(
            self.free_refinements
                .keys()
                .filter(|name| !self.identities.contains_key(*name)),
        )
    }

    pub(super) fn captured(&self, body: &Expr, var: &str) -> Self
    where
        T: Clone,
    {
        let mut names = BTreeSet::new();
        plumb_syntax::ast::free_names(body, &mut vec![var], &mut |path, column| {
            let name = path.dotted();
            if let Some(column) = column {
                names.insert(format!("{name}[{column}]"));
            }
            names.insert(name);
        });
        let mut local = self.clone();
        local
            .free_refinements
            .retain(|name, _| names.contains(name));
        local.values.retain(|name, _| names.contains(name));
        local.uncertain.retain(|name, _| names.contains(name));
        local.delayed.retain(|name, _| names.contains(name));
        local.observations.retain(|name, _| names.contains(name));
        local.inline_rows.retain(|name, _| names.contains(name));
        local.lets.retain(|name, _| names.contains(name));
        local
    }

    /// Observations, inline rows, and branch refinements of free names a local also binds: the
    /// bindings `keys` does not yield, so an integral's key cannot record them.
    pub(super) fn has_unkeyed_bindings(&self) -> bool {
        !self.observations.is_empty()
            || !self.inline_rows.is_empty()
            || self
                .free_refinements
                .keys()
                .any(|name| self.identities.contains_key(name))
    }

    pub(super) fn map<'b, U>(
        &'b self,
        f: impl Fn(&T) -> Option<U> + Copy + 'b,
    ) -> Option<Env<'b, U>> {
        let mut out: Env<U> = self
            .values
            .iter()
            .map(|(k, v)| Some((k.clone(), f(v)?)))
            .collect::<Option<_>>()?;
        out.observations = self
            .observations
            .iter()
            .map(|(k, v)| Some((k.clone(), f(v)?)))
            .collect::<Option<_>>()?;
        out.uncertain = self.uncertain.clone();
        for (k, thunk) in &self.delayed {
            out.defer(k.clone(), thunk.counter.clone(), move || {
                f(thunk.get()?).ok_or_else(domain)
            });
        }
        out.inline_rows.clone_from(&self.inline_rows);
        out.free_refinements = self
            .free_refinements
            .iter()
            .map(|(name, value)| Some((name.clone(), f(value)?)))
            .collect::<Option<_>>()?;
        out.identities.clone_from(&self.identities);
        Some(out)
    }
}

impl<T: Field> Env<'_, T> {
    pub(super) fn has_interval(&self) -> bool {
        self.values.values().any(Field::has_interval)
    }
}

impl<T> FromIterator<(String, T)> for Env<'_, T> {
    fn from_iter<I: IntoIterator<Item = (String, T)>>(values: I) -> Self {
        let mut env = Self::new();
        for (name, value) in values {
            env.insert(name, value);
        }
        env
    }
}

impl<T, const N: usize> From<[(String, T); N]> for Env<'_, T> {
    fn from(values: [(String, T); N]) -> Self {
        values.into_iter().collect()
    }
}

#[doc(hidden)]
pub type IntegralKey = (plumb_syntax::span::Span, Vec<(String, String)>, String);
#[doc(hidden)]
pub type IntegralCache = BTreeMap<IntegralKey, BTreeMap<Q, Interval>>;

pub(super) type StableCalls = Rc<RefCell<BTreeMap<String, V>>>;

const MAX_MEMOIZED_CALLS: usize = 16_384;

/// Memos shared across parameter boxes outlive many boxes, so a memo holds a bounded number of
/// calls and drops its first key when full.
pub(super) fn bounded_insert<T>(memo: &RefCell<BTreeMap<String, T>>, key: String, value: T) {
    let mut memo = memo.borrow_mut();
    if memo.len() >= MAX_MEMOIZED_CALLS && !memo.contains_key(&key) {
        memo.pop_first();
    }
    memo.insert(key, value);
}

/// What a call read besides its arguments, which decides how long its value holds.
#[derive(Clone, Copy)]
pub(super) struct CallReads {
    rows: bool,
    interpolations: bool,
    parameters: bool,
    complete_quadrature: bool,
}

impl CallReads {
    /// The value holds for every row of the context.
    pub(super) fn per_context(self) -> bool {
        !self.rows && !self.interpolations
    }

    /// The value also holds across parameter boxes: it read no parameter value and its
    /// integrals ran to full tolerance.
    pub(super) fn stable(self) -> bool {
        self.per_context() && !self.parameters && self.complete_quadrature
    }
}

#[doc(hidden)]
pub struct Ctx<'a> {
    pub(super) program: &'a ElaboratedProgram,
    globals: BTreeMap<String, Real>,
    /// Counts reads of the parameter values, explicit or bound in `globals`.
    global_reads: Cell<u64>,
    pub(super) model_coordinates: BTreeMap<String, Real>,
    #[doc(hidden)]
    pub integrals: RefCell<IntegralCache>,
    #[doc(hidden)]
    pub graph_integrals: super::consistency::IntegralMemo,
    guard_scan: Cell<bool>,
    /// Guard scans also enclose integrals and roots by certified evaluation, not only rectangles.
    pub(super) guard_refinement: bool,
    graph_quadrature: bool,
    pub(super) memo: RefCell<BTreeMap<String, V>>,
    pub(super) differentiating_root: Cell<bool>,
    root_integrals: RefCell<Option<super::consistency::IntegralMemo>>,
    root_slope_used_quadrature: Cell<bool>,
    /// Calls that read no parameter value, kept across parameter boxes.
    stable_memo: StableCalls,
    stable_models: RefCell<BTreeMap<String, Tm>>,
    pub(super) row_reads: Cell<u64>,
    checked_row_sources: RefCell<BTreeSet<(String, String)>>,
    pub(super) uncertain_interpolations: std::rc::Rc<Cell<u64>>,
    #[doc(hidden)]
    pub step_limit: u64,
    #[doc(hidden)]
    pub steps: Cell<u64>,
    pub(super) nesting: Cell<u32>,
    pub(super) fresh: Cell<u64>,
    /// Quadratures, certified roots and shared integral reads so far: their results can depend
    /// on the steps already spent or on state other contexts share.
    pub(super) history_reads: Cell<u64>,
    pub(super) memo_hits: Cell<u64>,
    /// While predictions reused from other contexts stand in for evaluations this context
    /// skipped, the calls those evaluations would have memoized; its step count is then only an
    /// upper bound.
    pub(super) skipped_calls: Cell<Option<usize>>,
    pub(super) diverged: Cell<bool>,
}

impl Ctx<'_> {
    fn record_interpolation<E: Clone + From<Failure>>(
        &self,
        grid: &structured::Grid<E>,
        bound: Option<&Interval>,
        enclosure: &Interval,
    ) {
        if (grid.is_monotone() && !enclosure.is_point()) || bound.is_some_and(|b| !b.is_zero()) {
            self.uncertain_interpolations
                .set(self.uncertain_interpolations.get() + 1);
        }
    }

    #[doc(hidden)]
    pub fn new(program: &ElaboratedProgram) -> Ctx<'_> {
        Ctx {
            program,
            globals: BTreeMap::new(),
            global_reads: Cell::new(0),
            model_coordinates: BTreeMap::new(),
            integrals: RefCell::new(BTreeMap::new()),
            graph_integrals: Default::default(),
            guard_scan: Cell::new(false),
            guard_refinement: false,
            graph_quadrature: false,
            memo: RefCell::new(BTreeMap::new()),
            differentiating_root: Cell::new(false),
            root_integrals: Default::default(),
            root_slope_used_quadrature: Cell::new(false),
            stable_memo: Default::default(),
            stable_models: RefCell::new(BTreeMap::new()),
            row_reads: Cell::new(0),
            checked_row_sources: RefCell::default(),
            uncertain_interpolations: Default::default(),
            step_limit: MAX_EVAL_STEPS,
            steps: Cell::new(0),
            nesting: Cell::new(0),
            fresh: Cell::new(0),
            history_reads: Cell::new(0),
            memo_hits: Cell::new(0),
            skipped_calls: Cell::new(None),
            diverged: Cell::new(false),
        }
    }

    pub(super) fn memoized_calls(&self) -> usize {
        self.memo.borrow().len()
            + self.stable_memo.borrow().len()
            + self.stable_models.borrow().len()
    }

    /// The calls the fullest memo of this context holds before it drops one.
    pub(super) fn memo_room(&self) -> usize {
        let fullest = [
            self.memo.borrow().len(),
            self.stable_memo.borrow().len(),
            self.stable_models.borrow().len(),
        ]
        .into_iter()
        .max()
        .unwrap_or(0);
        MAX_MEMOIZED_CALLS.saturating_sub(fullest)
    }

    /// Marks an evaluation whose result can depend on this context's history. A context whose
    /// step count reused predictions only bound cannot run it.
    pub(super) fn read_history(&self) -> EvalResult<()> {
        self.history_reads.set(self.history_reads.get() + 1);
        if self.skipped_calls.get().is_some() {
            self.diverged.set(true);
            return Err(EvalError::Unresolved(
                "reused predictions cannot stand in for this evaluation".into(),
            ));
        }
        Ok(())
    }

    /// Evaluates a certified root's residual slope, where integrals differentiate under the
    /// integral sign instead of refusing an integrand that depends on the root.
    pub(super) fn differentiate_root<R>(&self, slope: impl FnOnce() -> R) -> R {
        self.with_root_differentiation(true, slope)
    }

    /// Evaluates an ordinary quadrature integrand, which never reads the root, so integrals
    /// nested in it are integrated rather than differentiated.
    pub(super) fn quadrature_integrand<R>(&self, integrand: impl FnOnce() -> R) -> R {
        self.with_root_differentiation(false, integrand)
    }

    fn with_root_differentiation<R>(&self, on: bool, f: impl FnOnce() -> R) -> R {
        let outer = self.differentiating_root.replace(on);
        let out = f();
        self.differentiating_root.set(outer);
        out
    }

    #[doc(hidden)]
    pub fn globals(&self) -> &BTreeMap<String, Real> {
        self.read_globals();
        &self.globals
    }

    #[doc(hidden)]
    pub fn set_globals(&mut self, globals: BTreeMap<String, Real>) -> BTreeMap<String, Real> {
        std::mem::replace(&mut self.globals, globals)
    }

    /// Forgets the calls memoized under the current parameter values.
    #[doc(hidden)]
    pub fn forget_parameter_calls(&mut self) {
        self.memo.get_mut().clear();
    }

    pub(super) fn guard_scan(&self) -> bool {
        self.guard_scan.get()
    }

    pub(super) fn set_guard_scan(&self, on: bool) {
        self.guard_scan.set(on);
    }

    pub(super) fn without_guard_scan<R>(&self, f: impl FnOnce() -> R) -> R {
        struct Restore<'a>(&'a Cell<bool>, bool);
        impl Drop for Restore<'_> {
            fn drop(&mut self) {
                self.0.set(self.1);
            }
        }
        let _restore = Restore(&self.guard_scan, self.guard_scan.replace(false));
        f()
    }

    /// The evaluation modes a memoized value depends on besides its call.
    pub(super) fn modes(&self) -> (bool, bool, bool) {
        (
            self.guard_scan.get(),
            self.graph_quadrature,
            self.differentiating_root.get(),
        )
    }

    pub(super) fn share_stable_calls(&mut self, calls: &StableCalls) {
        self.stable_memo = Rc::clone(calls);
    }

    /// Evaluates a call and reports what it read besides its arguments.
    pub(super) fn tracked<R>(&self, eval: impl FnOnce() -> R) -> (R, CallReads) {
        let rows = self.row_reads.get();
        let interpolations = self.uncertain_interpolations.get();
        let parameters = self.global_reads.get();
        let (out, complete_quadrature) = crate::num::with_complete_quadrature(eval);
        let reads = CallReads {
            rows: rows != self.row_reads.get(),
            interpolations: interpolations != self.uncertain_interpolations.get(),
            parameters: parameters != self.global_reads.get(),
            complete_quadrature,
        };
        (out, reads)
    }

    pub(super) fn read_globals(&self) {
        self.global_reads.set(self.global_reads.get() + 1);
    }

    pub(super) fn work_limit(&self, detail: String) -> EvalError {
        if self.guard_scan.get() {
            EvalError::DefGuard(DefGuardFailure {
                violated: false,
                retry: false,
                exhausted: true,
                detail: format!("domain guard certification incomplete: {detail}"),
            })
        } else {
            EvalError::WorkLimit(detail)
        }
    }

    pub(super) fn step(&self) -> EvalResult<()> {
        self.charge_steps(1)
    }

    fn charge_steps(&self, count: u64) -> EvalResult<()> {
        let steps = self.steps.get().saturating_add(count);
        if steps > self.step_limit {
            return Err(EvalError::WorkLimit(self.steps_exhausted()));
        }
        self.steps.set(steps);
        Ok(())
    }

    pub(super) fn steps_exhausted(&self) -> String {
        format!(
            "the evaluation step budget of {} steps ran out; simplify the expression or bind repeated subexpressions with `let`",
            self.step_limit
        )
    }

    #[doc(hidden)]
    pub fn with_rows(mut self, rows: usize) -> Self {
        self.step_limit = MAX_EVAL_STEPS
            .saturating_add(50_000u64.saturating_mul(rows as u64))
            .min(500_000_000);
        self
    }

    #[doc(hidden)]
    pub fn use_graph_quadrature(&mut self, memo: &super::consistency::IntegralMemo) {
        self.graph_integrals = memo.clone();
        self.graph_quadrature = true;
    }

    pub(super) fn fresh_var(&self) -> u64 {
        let id = self.fresh.get();
        self.fresh.set(id + 1);
        id
    }
}

#[derive(Debug, Clone, serde::Serialize)]
#[doc(hidden)]
pub struct RowCtx {
    pub axes: Option<String>,
    pub index: Option<usize>,
    pub id: Option<String>,
    pub role: Option<String>,
    pub coords: Vec<Coord>,
}

#[derive(Debug, Clone, serde::Serialize)]
#[doc(hidden)]
pub struct Coord {
    pub name: String,
    pub role: Option<String>,
    pub source: Option<String>,
    #[doc(hidden)]
    pub unit_scale: UnitScale,
    pub dim: DimRatVec,
    pub value_si: Real,
}

impl Coord {
    pub(super) fn source_key(&self) -> &str {
        self.source.as_deref().unwrap_or(&self.name)
    }
}

impl RowCtx {
    pub(super) fn binder_coordinate(&self, arm: &Arm, name: &str) -> Option<&Real> {
        let index = arm.binders.iter().position(|b| b.text == name)?;
        self.coordinate_binders(arm)
            .ok()?
            .get(index)
            .copied()
            .flatten()
            .map(|c| &c.value_si)
    }

    pub(super) fn coordinate_binders(&self, arm: &Arm) -> Result<Vec<Option<&Coord>>, String> {
        let keys: Vec<_> = self.coords.iter().map(|c| c.name.as_str()).collect();
        crate::roles::coordinate_binders(arm, &keys).map(|indices| {
            indices
                .into_iter()
                .map(|i| i.map(|i| &self.coords[i]))
                .collect()
        })
    }
}

#[derive(Clone, Copy)]
#[doc(hidden)]
pub struct Ev<'e> {
    pub(super) cx: &'e Ctx<'e>,
    #[doc(hidden)]
    pub theory: Option<&'e ResolvedTheory>,
    /// The theory that supplies parameter values across lexical scope changes.
    #[doc(hidden)]
    pub parameter_theory: Option<&'e ResolvedTheory>,
    /// The instance whose chain the current helper reads, even inside an ancestor's body.
    pub(super) instance: Option<&'e ResolvedTheory>,
    /// The bridge or reduction whose arm is being evaluated.
    pub(super) owner: Option<Owner<'e>>,
    /// Which arm produces each role the comparison reads, and for which theory.
    pub(super) plan: Option<&'e Plan<'e>>,
    pub(super) row: Option<&'e RowCtx>,
    pub(super) cell_scale: &'e UnitScale,
    pub(super) depth: u32,
}

pub(super) enum ParameterSource<'a> {
    Binding,
    Definition(&'a ResolvedTheory, &'a Def),
}

fn unbound_parameter(owner: &ResolvedTheory, name: &str) -> EvalError {
    EvalError::Unbound(format!("`{}.{name}` {UNBOUND}", owner.name))
}

#[doc(hidden)]
pub type EvalResult<T> = Result<T, EvalError>;

pub(super) fn strict_operands<T, U>(
    lhs: EvalResult<T>,
    rhs: impl FnOnce() -> EvalResult<U>,
) -> EvalResult<(T, U)> {
    match lhs {
        Ok(a) => Ok((a, rhs()?)),
        Err(error @ (EvalError::AxisMismatch(_) | EvalError::Domain(_))) => Err(error),
        Err(error) => match rhs() {
            Err(domain @ (EvalError::AxisMismatch(_) | EvalError::Domain(_))) => Err(domain),
            _ => Err(error),
        },
    }
}

pub(super) fn strict_values<T>(values: impl Iterator<Item = EvalResult<T>>) -> EvalResult<Vec<T>> {
    let mut complete = Vec::with_capacity(values.size_hint().0);
    let mut incomplete = None;
    for value in values {
        match value {
            Ok(value) => complete.push(value),
            Err(error @ (EvalError::AxisMismatch(_) | EvalError::Domain(_))) => return Err(error),
            Err(error) => {
                incomplete.get_or_insert(error);
            }
        }
    }
    incomplete.map_or(Ok(complete), Err)
}

impl From<TableError> for EvalError {
    fn from(error: TableError) -> Self {
        match error {
            TableError::Domain(detail) => Self::Domain(detail),
            TableError::Indeterminate(detail) => Self::Unresolved(detail),
            TableError::WorkLimit(detail) => Self::WorkLimit(detail),
        }
    }
}

pub(super) fn nesting_exceeded() -> String {
    format!(
        "the expression nests deeper than {MAX_EVAL_NESTING} levels; group long chains of terms or bind intermediate results with `let`"
    )
}

impl From<Failure> for EvalError {
    fn from(failure: Failure) -> Self {
        match failure {
            Failure::Domain(detail) => Self::Domain(detail.into()),
            Failure::Unresolved(detail) => Self::Unresolved(detail.into()),
            Failure::WorkLimit(detail) => Self::WorkLimit(detail.into()),
            Failure::Unsupported(detail) => Self::Unsupported(detail.into()),
        }
    }
}

impl<'e> Ev<'e> {
    #[doc(hidden)]
    pub fn root(cx: &'e Ctx<'e>, row: Option<&'e RowCtx>, cell_scale: &'e UnitScale) -> Self {
        Self {
            cx,
            theory: None,
            parameter_theory: None,
            instance: None,
            owner: None,
            plan: None,
            row,
            cell_scale,
            depth: 0,
        }
    }

    #[doc(hidden)]
    pub fn real(&self, e: &Expr, env: &Env<V>) -> EvalResult<Real> {
        self.eval::<V>(e, env)?.into_real()
    }

    #[doc(hidden)]
    pub fn eval<T: Field>(&self, e: &Expr, env: &Env<T>) -> EvalResult<T> {
        let cx = self.cx;
        cx.step()?;
        let nesting = cx.nesting.get();
        if nesting >= MAX_EVAL_NESTING {
            return Err(EvalError::WorkLimit(nesting_exceeded()));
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
                let s = unit_scale(&self.cx.program.resolved.units, unit)
                    .ok_or("unit has no SI scale")?;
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
                piecewise(self.cx, guard, yes, no, env, false, |e, inner| {
                    self.eval(e, inner)
                })
            }
            ExprKind::Let { var, value, body } => {
                if !body.reads(&var.text) {
                    return self.eval(body, env);
                }
                let inner = self.let_env(&var.text, value, env, |ev, e, env| ev.eval(e, env));
                self.eval(body, &inner)
            }
            ExprKind::Fold {
                op,
                var,
                over,
                body,
            } => self.fold(op, &var.text, over, body, env),
            ExprKind::Array(_) | ExprKind::Subscript { .. } => {
                self.collection(e, env, |ev, e, env| ev.eval(e, env))
            }
            ExprKind::Lookup { .. } => lookup_table(self, &e.kind, env, Ev::eval),
            ExprKind::Index { base, column } => {
                column_value(self, base, &column.value, env, Ev::eval)
            }
            _ => Err("expression is not a real-valued term".into()),
        }
    }

    pub(super) fn collection<T: Field>(
        &self,
        expr: &Expr,
        env: &Env<T>,
        eval: impl Fn(&Ev<'e>, &Expr, &Env<T>) -> EvalResult<T> + Copy,
    ) -> EvalResult<T> {
        match &expr.kind {
            ExprKind::Array(items) => array(GuardScan::values(
                self.cx.guard_scan(),
                items.iter().map(|item| eval(self, item, env)),
            )?),
            ExprKind::Subscript { base, index } => {
                let base_value = eval(self, base, env);
                let (value, index) = GuardScan::operands(
                    self.cx.guard_scan(),
                    base_value.as_ref().map_err(Clone::clone),
                    || {
                        let index = eval(self, index, env)?
                            .constant()
                            .ok_or("array index requires a scalar value")?
                            .iv();
                        structured::check_index(&index)?;
                        if base_value.is_err()
                            && let Some(&len) = self
                                .cx
                                .program
                                .subscript_lengths
                                .get(&(self.theory.map(|t| t.span), expr.span))
                        {
                            structured::index(&index, len)?;
                        }
                        Ok(index)
                    },
                )?;
                let items = value
                    .items()
                    .ok_or("numeric indexing requires a vector or matrix")?;
                let index = structured::index(&index, items.len())?;
                Ok(items[index].clone())
            }
            _ => unreachable!("called for a collection expression"),
        }
    }

    pub(super) fn let_env<'a, T: Field>(
        &self,
        name: &str,
        value: &'a Expr,
        env: &'a Env<'a, T>,
        eval: impl Fn(&Ev<'e>, &Expr, &Env<T>) -> EvalResult<T> + Copy + 'a,
    ) -> Env<'a, T>
    where
        'e: 'a,
    {
        let ev = *self;
        let mut inner = env.clone();
        inner.defer_let(
            name.to_owned(),
            value,
            env,
            self.cx.uncertain_interpolations.clone(),
            move |scope| eval(&ev, value, scope),
        );
        inner
    }

    pub(super) fn interpolation<T: Field>(
        &self,
        call: &InterpolationCall<'_>,
        mut eval: impl FnMut(&Expr) -> EvalResult<T>,
        mut cell: impl FnMut(&Ev<'_>, &Expr) -> EvalResult<T>,
    ) -> EvalResult<T> {
        let program = self.cx.program;
        let grid_reader = Ev {
            theory: None,
            parameter_theory: self.parameter_theory(),
            plan: None,
            owner: None,
            ..*self
        };
        let grid = structured::grid(
            &program.resolved,
            &program.typed_tables,
            call,
            |error| matches!(error, EvalError::Domain(_)),
            |expr| {
                cell(&grid_reader, expr)?
                    .constant()
                    .and_then(|value| value.exact().cloned())
                    .ok_or_else(|| {
                        EvalError::Unresolved(
                            "cannot certify an exact interpolation grid cell".into(),
                        )
                    })
            },
        );
        let one = UnitScale::one();
        let (x_scale, y_scale) = grid.as_ref().map_or((&one, &one), |(_, x, y)| (x, y));
        let real = |value: T, scale: &UnitScale| -> EvalResult<Real> {
            value
                .constant()
                .and_then(|scalar| scalar.unscale_unit(scale))
                .ok_or_else(|| {
                    "interpolation requires a scalar enclosure in the current evaluator".into()
                })
        };
        let x = eval(call.x).and_then(|v| {
            let x = real(v, x_scale)?.iv();
            if let Ok((grid, _, _)) = &grid {
                grid.check_query(&x)?;
            }
            Ok(x)
        });
        let inputs = GuardScan::operands(self.cx.guard_scan(), x, || {
            let bound = call
                .bound
                .map(|e| Ok::<_, EvalError>(real(eval(e)?, y_scale)?.iv()))
                .transpose()?;
            structured::check_bound(bound.as_ref())?;
            Ok(bound)
        });
        let ((grid, _, y_scale), (x, bound)) =
            GuardScan::operands(self.cx.guard_scan(), grid, || inputs)?;
        let enclosure = grid.enclose(&x, bound.as_ref())?;
        self.cx
            .record_interpolation(&grid, bound.as_ref(), &enclosure);
        lift(Real::from_interval(enclosure).scale_unit(&y_scale))
    }

    fn binary<T: Field>(&self, op: BinOp, lhs: &Expr, rhs: &Expr, env: &Env<T>) -> EvalResult<T> {
        let (a, b) = strict_operands(self.eval(lhs, env), || self.eval(rhs, env))?;
        let out = match op {
            BinOp::Add => a.add(&b),
            BinOp::Sub => {
                if a.items().is_none() && a.key().is_some() && a.key() == b.key() {
                    return lift(Real::int(0));
                }
                a.sub(&b)
            }
            BinOp::Pow => return power(&a, &b),
            BinOp::Mul => a.mul(&b),
            BinOp::Div => return divide(&a, &b),
            _ => return Err("logical operator in a real-valued term".into()),
        };
        out.ok_or_else(domain)
    }

    pub(super) fn parameter_theory(&self) -> Option<&'e ResolvedTheory> {
        self.parameter_theory
            .or_else(|| self.plan.and_then(|plan| plan.theory))
            .or_else(|| self.owner.and_then(|owner| self.arm_theory(owner)))
    }

    pub(super) fn reads_root(&self) -> bool {
        self.instance.is_none_or(|instance| {
            self.parameter_theory()
                .is_some_and(|root| root.name == instance.name)
        })
    }

    /// A shared ancestor belongs to the current instance first. Only the comparison
    /// instance supplies bindings, including when a foreign helper explicitly names it.
    pub(super) fn enter(&self, theory: Option<&'e ResolvedTheory>) -> Option<&'e ResolvedTheory> {
        let p = &self.cx.program.resolved;
        let root = self.parameter_theory();
        let Some(theory) = theory else {
            return self.instance.or(root);
        };
        Some(p.member_instance(self.instance, root, theory))
    }

    pub(super) fn in_scope(&self, theory: Option<&'e ResolvedTheory>) -> Self {
        Self {
            theory,
            parameter_theory: self.parameter_theory(),
            instance: self.enter(theory),
            owner: None,
            ..*self
        }
    }

    /// Prefer the spelling of an imported theory on this instance's own chain.
    pub(super) fn qualifier(&self, owner: &str) -> Option<&'e ResolvedTheory> {
        let p = &self.cx.program.resolved;
        let id = plumb_syntax::ir::symbol_id(p, owner);
        self.instance
            .or_else(|| self.parameter_theory())
            .and_then(|scope| {
                p.theory_chain(scope)
                    .into_iter()
                    .find(|t| plumb_syntax::ir::symbol_id(p, &t.name) == id)
            })
            .or_else(|| p.theories.get(owner))
    }

    pub(super) fn member<'p>(&self, path: &'p Path) -> Option<(&'e ResolvedTheory, &'p str)> {
        match path.segments.as_slice() {
            [name] if !path.declaration => Some((self.theory?, &name.text)),
            [owner, name] => Some((self.qualifier(&owner.text)?, &name.text)),
            _ => None,
        }
    }

    pub(super) fn parameter_source(
        &self,
        owner: &'e ResolvedTheory,
        member: &str,
    ) -> Option<ParameterSource<'e>> {
        let active = self.enter(Some(owner))?;
        if self
            .cx
            .program
            .resolved
            .reads_parameter(active, member, false)
        {
            return (active.name == self.parameter_theory()?.name)
                .then_some(ParameterSource::Binding);
        }
        let def = active
            .defs
            .get(member)
            .filter(|def| def.params.is_empty())?;
        Some(ParameterSource::Definition(active, def))
    }

    fn parameter<T: Field>(&self, owner: &'e ResolvedTheory, member: &str) -> EvalResult<T> {
        let unbound = || unbound_parameter(owner, member);
        match self.parameter_source(owner, member).ok_or_else(unbound)? {
            ParameterSource::Binding => {
                lift(self.cx.globals().get(member).cloned().ok_or_else(unbound)?)
            }
            ParameterSource::Definition(theory, def) => {
                self.call_def(def, Some(theory), Env::new())
            }
        }
    }

    pub(super) fn name<T: Field>(&self, path: &Path, env: &Env<T>) -> EvalResult<T> {
        let p = &self.cx.program.resolved;
        if !path.declaration {
            let local = match path.segments.as_slice() {
                [id] => env.lookup(&id.text)?,
                _ => env.lookup(&path.dotted())?,
            };
            if let Some(value) = local {
                return Ok(value.clone());
            }
        }
        if let Some(role) = path.role_ref() {
            let (owner, arm) = self.role_arm(role)?;
            return self.call_arm(owner, arm, Vec::new());
        }
        if let Some((theory, name)) = self.member(path) {
            if p.reads_parameter(theory, name, false) {
                return self.parameter(theory, name);
            }
            if let Some(def) = theory.defs.get(name) {
                return self.call_def(def, Some(theory), Env::new());
            }
        }
        if let [seg] = path.segments.as_slice() {
            let n = seg.text.as_str();
            if let Some(d) = p.defs.get(n) {
                return self.call_def(&d.def, None, Env::new());
            }
            if let Some(c) = p.conventions.get(n) {
                let ev = Ev {
                    depth: self.deeper()?,
                    ..self.in_scope(None)
                };
                return ev.eval(&c.value, &Env::new());
            }
            if let Some(v) = env.observations.get(n) {
                return Ok(v.clone());
            }
            if p.observables.contains_key(n) {
                return Err(format!(
                    "observable `{n}` must be passed as an explicit value input so its uncertainty can be propagated"
                ).into());
            }
            if path.builtin_ref() == Some("ones") {
                return lift(Real::int(1));
            }
            if path.builtin_ref() == Some("pi") {
                return lift(Real::from_interval(Interval::pi()));
            }
        }
        if let Some(matrix) =
            structured::matrix(p, &self.cx.program.artifacts, &path.dotted(), |cells| {
                self.cx.charge_steps(cells as u64).is_ok()
            })
        {
            let structured::Matrix { rows, scale } = matrix?;
            return array(
                rows.into_iter()
                    .map(|row| {
                        array(
                            row.into_iter()
                                .map(|value| lift(Real::Exact(value).scale_unit(&scale)))
                                .collect::<Result<_, _>>()?,
                        )
                    })
                    .collect::<Result<_, _>>()?,
            );
        }
        if let Some(LoadedArtifact::Dense(data, _, _)) =
            self.cx.program.artifacts.get(&path.dotted())
        {
            if data.shape.len() != 1 {
                return Err("a value stage requires a one-dimensional vector".into());
            }
            let (index, _) = self.implicit_row(&path.dotted())?;
            let value = data
                .data
                .get(index)
                .ok_or_else(|| EvalError::Unbound(NO_ROW.into()))?;
            return lift(
                Real::Exact(Q::from_float(*value).ok_or_else(domain)?).scale_unit(self.cell_scale),
            );
        }
        // Outside a role plan an at-binding can supply a free name, after lexical lookup.
        if !path.declaration
            && self.plan.is_none()
            && let [id] = path.segments.as_slice()
            && let Some(value) = self.cx.globals().get(&id.text)
        {
            return lift(value.clone());
        }
        Err(EvalError::Unbound(format!(
            "`{}` {UNBOUND}",
            path.display_name()
        )))
    }

    fn call<T: Field>(&self, callee: &Path, args: &[Arg], env: &Env<T>) -> EvalResult<T> {
        let p = &self.cx.program.resolved;
        if let Some(role) = callee.role_ref() {
            let (owner, arm) = self.role_arm(role)?;
            let names: Vec<String> = p
                .arm_arguments(role, arm)
                .into_iter()
                .map(str::to_string)
                .collect();
            let vals = self.bind_positional(&names, args, env)?;
            return self.eval_arm(
                owner,
                arm,
                if arm.binders.is_empty() {
                    Env::new()
                } else {
                    vals
                },
            );
        }
        if let [seg] = callee.segments.as_slice()
            && !callee.declaration
        {
            self.check_call_binding(&seg.text, env)?;
        }
        if let Some((theory, name)) = self.member(callee)
            && (callee.segments.len() == 1 || !env.contains(&callee.dotted()))
        {
            if let Some(def) = theory.defs.get(name) {
                let vals = self.bind_params(&def.params, args, env)?;
                return self.call_def(def, Some(theory), vals);
            }
            if args.is_empty() && p.parameter_replaces_def(theory, name) {
                return self.parameter(theory, name);
            }
        }
        if let [seg] = callee.segments.as_slice()
            && let Some(d) = p.defs.get(&seg.text)
        {
            let vals = self.bind_params(&d.def.params, args, env)?;
            return self.call_def(&d.def, None, vals);
        }
        if let Some(n) = callee.builtin_ref() {
            if n == "len"
                && let Some(value) = table_length(self, args, env)
            {
                return value;
            }
            if let Some(call) = InterpolationCall::parse(n, args) {
                return self.interpolation(
                    &call,
                    |e| self.eval(e, env),
                    |ev, cell| ev.eval(cell, &Env::new()),
                );
            }
            if let Some(value) = radian_literal(&self.cx.program.resolved.units, n, args, |e| {
                self.eval(e, env)
            }) {
                return value;
            }
            let vals = strict_values(args.iter().map(|a| self.eval(&a.value, env)))?;
            return self.builtin(n, vals);
        }
        Err(format!("`{}` is not callable here", callee.display_name()).into())
    }

    pub(super) fn check_call_binding<T>(&self, name: &str, env: &Env<T>) -> EvalResult<()> {
        if env.contains(name)
            || self.theory.is_some_and(|t| {
                self.cx.program.resolved.reads_parameter(t, name, true)
                    && !self.cx.program.resolved.parameter_replaces_def(t, name)
            })
        {
            return Err(format!("local function `{name}` has no callable value").into());
        }
        Ok(())
    }

    fn bind_params<T: Field>(
        &self,
        params: &[Param],
        args: &[Arg],
        env: &Env<T>,
    ) -> EvalResult<Env<'e, T>> {
        let names: Vec<String> = params.iter().map(|p| p.name.text.clone()).collect();
        self.bind_positional(&names, args, env)
    }

    pub(super) fn bind_positional<T: Field>(
        &self,
        names: &[String],
        args: &[Arg],
        env: &Env<T>,
    ) -> EvalResult<Env<'e, T>> {
        if args.len() != names.len() {
            return Err("argument count does not match the parameters".into());
        }
        let mut slots: Vec<Option<(T, bool)>> = vec![None; names.len()];
        let mut next = 0;
        let values = strict_values(
            args.iter()
                .map(|arg| self.eval_argument(arg, |e| self.eval(e, env))),
        )?;
        for (arg, value) in args.iter().zip(values) {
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
                return Err("argument bound twice".into());
            }
            slots[idx] = Some(value);
        }
        let mut bound = Env::new();
        for (name, (value, uncertain)) in names.iter().zip(slots.into_iter().flatten()) {
            bound.insert_argument(name.clone(), value, uncertain, self.cx);
        }
        Ok(bound)
    }

    pub(super) fn eval_argument<T>(
        &self,
        arg: &Arg,
        eval: impl FnOnce(&Expr) -> EvalResult<T>,
    ) -> EvalResult<(T, bool)> {
        let before = self.cx.uncertain_interpolations.get();
        let value = eval(&arg.value)?;
        Ok((value, before != self.cx.uncertain_interpolations.get()))
    }

    /// Equal interval arguments share an enclosure, but only exact arguments make the result an
    /// identity: independent quantities can carry equal intervals.
    pub(super) fn call_key<T: Field>(
        qual: &str,
        vals: &BTreeMap<String, T>,
    ) -> Option<(String, bool)> {
        let mut exact = true;
        let args = vals
            .values()
            .map(|v| {
                let value = v.constant()?;
                Some(value.exact().map_or_else(
                    || {
                        exact = false;
                        let iv = value.iv();
                        format!("[{},{}]", q_canonical(&iv.lo), q_canonical(&iv.hi))
                    },
                    q_canonical,
                ))
            })
            .collect::<Option<Vec<String>>>()?;
        Some((format!("{qual}({})", args.join(",")), exact))
    }

    pub(super) fn deeper(&self) -> EvalResult<u32> {
        if self.depth >= MAX_CALL_DEPTH {
            return Err(self.cx.work_limit(format!(
                "definition calls nest deeper than {MAX_CALL_DEPTH} levels; call fewer definitions in a chain"
            )));
        }
        Ok(self.depth + 1)
    }

    fn call_def<T: Field>(
        &self,
        def: &'e Def,
        theory: Option<&'e ResolvedTheory>,
        vals: Env<T>,
    ) -> EvalResult<T> {
        let qual = match theory {
            Some(t) => format!("{}.{}", t.name, def.name.text),
            None => def.name.text.clone(),
        };
        let ev = Ev {
            depth: self.deeper()?,
            ..self.in_scope(theory)
        };
        check_def_guard(def, false, |expr| ev.eval(expr, &vals))?;
        ev.eval_bound(&def.body, &qual, vals)
    }

    // Row/cell access is the only implicit row input. Tracking it through nested calls also
    // covers data-dependent branches and failed speculative polynomial evaluations.
    #[doc(hidden)]
    pub fn eval_bound<T: Field>(&self, body: &Expr, qual: &str, env: Env<T>) -> EvalResult<T> {
        let key = if env.uncertain.is_empty() {
            Self::call_key(qual, &env.values)
        } else {
            None
        };
        self.keyed_eval(body, key, env)
    }

    pub(super) fn keyed_eval<T: Field>(
        &self,
        body: &Expr,
        key: Option<(String, bool)>,
        env: Env<T>,
    ) -> EvalResult<T> {
        self.keyed_eval_in(body, key, &env)
    }

    fn keyed_eval_in<T: Field>(
        &self,
        body: &Expr,
        key: Option<(String, bool)>,
        env: &Env<T>,
    ) -> EvalResult<T> {
        let cx = self.cx;
        // Every input of a call besides its arguments and the parameter values it reads.
        let key = key.map(|(k, identity)| {
            (
                format!(
                    "{k}|{:?}|{:?}|{:?}|{:?}|{}|{}|{:?}|{}",
                    body.span,
                    self.plan.map(Plan::id),
                    self.parameter_theory().map(|t| &t.name),
                    self.instance.map(|t| &t.name),
                    q_canonical(&self.cell_scale.exact),
                    self.cell_scale.pi_pow,
                    cx.modes(),
                    crate::num::interval_bits(),
                ),
                identity,
            )
        });
        if let Some((k, _)) = &key {
            if let Some(hit) = T::recall(&cx.memo, k) {
                cx.read_globals();
                cx.memo_hits.set(cx.memo_hits.get() + 1);
                return Ok(hit);
            }
            if let Some(hit) = T::recall(&cx.stable_memo, k) {
                cx.memo_hits.set(cx.memo_hits.get() + 1);
                return Ok(hit);
            }
        }
        let (out, reads) = cx.tracked(|| self.eval(body, env));
        let mut out = out?;
        if let Some((k, identity)) = key
            && !reads.interpolations
        {
            if !reads.rows {
                if identity && out.key().is_none() {
                    out = out.with_key(k.clone());
                }
                if reads.stable() {
                    out.remember(&cx.stable_memo, k);
                } else {
                    out.remember(&cx.memo, k);
                }
            } else if identity && out.key().is_none() {
                // Keep exact self-cancellation (e.g. f(x) - f(x)) within a single row without sharing across rows.
                out = out.with_key(format!("{k}|row:{:?}", self.row.map(|r| r.index)));
            }
        }
        Ok(out)
    }

    /// The arm that produces a role read in an arm body: the plan's, which lets a theory replace a
    /// role its parent's bridge reads, else the sibling arm of the same bridge or reduction.
    pub(super) fn role_arm(&self, role: &str) -> EvalResult<(Owner<'e>, &'e Arm)> {
        self.plan
            .and_then(|plan| plan.producer(role))
            .map(|producer| (producer.owner, producer.arm))
            .or_else(|| {
                let owner = self.owner?;
                Some((owner, owner.arm(role)?))
            })
            .ok_or_else(|| format!("role `{role}` has no producer here").into())
    }

    /// A bridge arm reads the parameters and defs of the compared theory, which may extend the theory
    /// the bridge was declared for; a reduction arm reads roles only.
    pub(super) fn call_arm<T: Field>(
        &self,
        owner: Owner<'e>,
        arm: &'e Arm,
        vals: Vec<(String, T)>,
    ) -> EvalResult<T> {
        self.eval_arm(owner, arm, vals.into_iter().collect())
    }

    fn eval_arm<T: Field>(&self, owner: Owner<'e>, arm: &'e Arm, env: Env<T>) -> EvalResult<T> {
        let qual = format!("{}.{}", owner.name(), arm.label.dotted());
        let ev = Ev {
            owner: Some(owner),
            depth: self.deeper()?,
            ..self.in_scope(self.arm_theory(owner))
        };
        ev.eval_bound(&arm.body, &qual, env)
    }

    pub(super) fn arm_theory(&self, owner: Owner<'e>) -> Option<&'e ResolvedTheory> {
        match owner {
            Owner::Bridge(bridge) => self
                .plan
                .and_then(|plan| plan.theory)
                .or_else(|| bridge_theory(&self.cx.program.resolved, bridge)),
            Owner::Reduction(_) => None,
        }
    }

    pub(super) fn builtin<T: Field>(&self, name: &str, vals: Vec<T>) -> EvalResult<T> {
        match (name, vals.as_slice()) {
            ("len", [v]) => {
                return lift(Real::int(
                    v.items().ok_or("len requires a vector or matrix")?.len() as i128,
                ));
            }
            ("dot", [u, v]) => return dot(u, v),
            ("transpose", [m]) => {
                let rows = m.items().ok_or("`transpose` requires a matrix")?;
                let rows = rows.iter().map(vector).collect::<EvalResult<Vec<_>>>()?;
                let cols =
                    structured::transpose(&rows).ok_or("matrix rows must have equal lengths")?;
                return array(cols.into_iter().map(array).collect::<EvalResult<_>>()?);
            }
            ("chebyshev", [n, x]) => {
                let degree = n
                    .constant()
                    .and_then(|n| n.exact().cloned())
                    .filter(|n| n.is_integer() && !n.is_negative())
                    .and_then(|n| n.numer().to_usize())
                    .filter(|n| *n <= plumb_syntax::ast::MAX_CHEBYSHEV_DEGREE)
                    .ok_or_else(|| EvalError::Domain(crate::claims::CHEBYSHEV_DEGREE.into()))?;
                let one = lift(Real::int(1))?;
                if degree == 0 {
                    return Ok(one);
                }
                let two_x = x.mul(&lift(Real::int(2))?).ok_or_else(domain)?;
                let (mut previous, mut current) = (one, x.clone());
                for _ in 1..degree {
                    let next = two_x.mul(&current).and_then(|v| v.sub(&previous));
                    previous = std::mem::replace(&mut current, next.ok_or_else(domain)?);
                }
                return Ok(current);
            }
            ("matvec", [m, v]) => {
                let rows = m.items().ok_or("`matvec` requires a matrix")?;
                return array(
                    rows.iter()
                        .map(|row| dot(row, v))
                        .collect::<Result<_, _>>()?,
                );
            }
            _ => {}
        }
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
                let rad = unit_symbol_scale(&self.cx.program.resolved.units, "rad")
                    .ok_or("std.core declares no radian scale")?;
                let rad = Real::int(1).scale_unit(&rad);
                if op.inverse() {
                    x.elementary(op).and_then(|v| v.mul(&T::lift(&rad)?))
                } else if !op.circular() {
                    x.elementary(op)
                } else {
                    x.div(&T::lift(&rad).ok_or_else(domain)?)
                        .and_then(|v| v.elementary(op))
                }
            }
            ("sqrt", [x]) if x.guard_range().is_some_and(|r| r.hi().is_negative()) => {
                return Err(EvalError::Domain(
                    "square root requires a nonnegative argument".into(),
                ));
            }
            ("sqrt", [x]) => x.pow_rat(1, 2),
            ("exp", [x]) => x.exp(),
            ("ln" | "log10", [x]) if x.guard_range().is_some_and(|r| !r.hi().is_positive()) => {
                return Err(EvalError::Domain(
                    "logarithm requires a positive argument".into(),
                ));
            }
            ("ln", [x]) => x.ln(),
            ("log10", [x]) => {
                let ten = T::lift(&Real::int(10)).ok_or_else(domain)?;
                x.ln().and_then(|l| l.div(&ten.ln()?))
            }
            ("abs", [x]) => x.abs(),
            ("min" | "max", [a, b]) => Some(
                a.extreme(b, name == "max")
                    .ok_or_else(|| format!("`{name}` needs constant arguments"))?,
            ),
            ("mod", [_, _]) => {
                let c = consts()?;
                match (c[0].exact(), c[1].exact()) {
                    (Some(a), Some(m)) => q_mod(a, m).and_then(|r| T::lift(&Real::Exact(r))),
                    _ => None,
                }
            }
            _ => return Err(format!("`{name}` is not an evaluable function").into()),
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
        let op = op.dotted();
        if matches!(op.as_str(), "sum" | "prod") {
            return table_fold(self, &op, var, over, body, env, |ev, e, inner| {
                ev.eval(e, inner)
            });
        }
        if op == "certified_root" {
            let (lo, hi) = range_bounds(over)
                .ok_or_else(|| EvalError::Domain("certified_root needs range(lo, hi)".into()))?;
            let (lo, hi) = strict_operands(self.eval(lo, env), || self.eval(hi, env))?;
            return root_value(
                self.cx,
                var,
                (&lo, &hi),
                env,
                || {
                    self.cx.graph_quadrature
                        && self.cx.globals().values().any(|r| !r.iv().is_point())
                },
                |inner| self.eval(body, inner),
                |inner| self.cx.differentiate_root(|| self.eval(body, inner)),
            );
        }
        if op != "integral" {
            return Err(format!("`{op}` folds are not evaluable here").into());
        }
        self.cx.read_history()?;
        let (a, b) = range_bounds(over).ok_or("integrals run over `range(a, b)`")?;
        let (a, b) = strict_operands(self.eval(a, env), || self.eval(b, env))?;
        let captured = env.captured(body, var);
        let env = &captured;

        let id = self.cx.fresh_var();
        let menv = env.map(Field::as_mpoly);
        if let (Some(mut menv), Some(lower), Some(upper)) = (menv, a.as_mpoly(), b.as_mpoly())
            && let Some(span) = upper.sub(&lower)
            && let Some(x) = span.mul(&MPoly::var(id)).and_then(|t| lower.add(&t))
        {
            menv.insert(var.to_string(), x);
            if let Ok(poly) = self.eval::<MPoly>(body, &menv)
                && let Some(out) = poly
                    .mul(&span)
                    .and_then(|p| p.integrate(id, &q_zero(), &q_one()))
                    .and_then(T::from_mpoly)
            {
                return Ok(out);
            }
        }
        let (a, b) = (a.constant(), b.constant());
        if let Some(slope) =
            root_slope_integral(self.cx, var, (a.clone(), b.clone()), env, |local| {
                self.eval(body, local)
            })
        {
            return slope;
        }
        let (Some(a), Some(b)) = (a, b) else {
            return Err("numerical quadrature requires limits independent of the active integration variable".into());
        };

        let jenv = env
            .map(Field::rebind)
            .ok_or("a nested integral depends non-polynomially on an outer variable")?;
        let scalar_env = env.map(Field::rebind).ok_or_else(domain)?;
        let ev = *self;
        let scalar = |x| {
            let mut e = scalar_env.clone();
            e.insert(var.to_string(), V::new(Real::from_interval(x)));
            ev.cx
                .quadrature_integrand(|| ev.real(body, &e))
                .map(|v| v.iv())
        };
        let jet = |j| {
            let mut e = jenv.clone();
            e.insert(var.to_string(), BJet::new(j));
            ev.cx
                .quadrature_integrand(|| ev.eval(body, &e))
                .and_then(|v| v.into_scalar().ok_or_else(domain))
        };
        if self.cx.graph_quadrature {
            use super::consistency::{IntegralEvaluator, IntegralInput};
            let target = graph_quad_tolerance();
            let globals = self
                .cx
                .globals()
                .iter()
                .map(|(name, value)| (name.clone(), V::new(value.clone())))
                .collect();
            let input = IntegralInput::new(
                IntegralEvaluator::Comparison,
                *self,
                (var, body),
                (&a, &b),
                (&globals, &scalar_env),
                &target,
            );
            let result = self.cx.graph_integrals.enclosure(self.cx, input, || {
                box_quadrature(self.cx, (&a, &b), &target, scalar, jet)
            })?;
            return lift(result);
        }
        let target = QuadTolerance::standard();
        let (Some(lo), Some(hi)) = (a.exact(), b.exact()) else {
            return lift(box_quadrature(self.cx, (&a, &b), &target, scalar, jet)?.0);
        };
        let integrate_seg = |a_pt: &Q, b_pt: &Q| {
            let failure = RefCell::new(None);
            match quadrature(
                a_pt,
                b_pt,
                8,
                &target,
                &|x| quadrature_sample(scalar(x), &failure),
                &|x| quadrature_sample(jet(x), &failure),
            ) {
                Ok(iv) => Ok(iv),
                Err(crate::num::QuadratureFailure::InconsistentEnclosure) => Err(
                    EvalError::Domain(crate::num::QuadratureFailure::INCONSISTENT_DETAIL.into()),
                ),
                Err(crate::num::QuadratureFailure::Undefined) => Err(failure
                    .into_inner()
                    .unwrap_or_else(|| "certified quadrature failed".into())),
            }
        };

        let root_integrals = self.cx.root_integrals.borrow().clone();
        if let Some(integrals) = root_integrals
            && !T::smooth()
        {
            use super::consistency::{IntegralEvaluator, IntegralInput};
            let globals = self
                .cx
                .globals()
                .iter()
                .map(|(name, value)| (name.clone(), V::new(value.clone())))
                .collect();
            if let Some(input) = IntegralInput::new(
                IntegralEvaluator::Comparison,
                *self,
                (var, body),
                (&a, &b),
                (&globals, &scalar_env),
                &target,
            ) {
                let value = integrals.enclosure(self.cx, Some(input), || {
                    let (result, capped) =
                        crate::num::with_interval_attempt(crate::num::interval_bits(), || {
                            integrate_seg(lo, hi)
                        });
                    if capped {
                        crate::num::QUADRATURE_CAPPED.set(true);
                    }
                    Ok((Real::from_interval(result?), !capped))
                })?;
                return lift(value);
            }
        }

        // Reuse cumulative segments `[0, hi]` when `lo == 0` and `hi >= 0` with exact captured bindings.
        let bindings = (lo.is_zero()
            && !hi.is_negative()
            && env.delayed.is_empty()
            && env.observations.is_empty()
            && env.free_refinements.is_empty())
        .then(|| {
            env.values
                .iter()
                .filter(|(k, _)| k.as_str() != var && (body.reads(k) || k.contains('[')))
                .map(|(k, v)| Some((k.clone(), q_canonical(v.constant()?.exact()?))))
                .collect::<Option<Vec<_>>>()
        })
        .flatten();
        let iv = if let Some(bindings) = bindings {
            let context = format!(
                "{:?}|{:?}|{:?}|{}|{}|{}",
                self.theory.map(|t| &t.name),
                self.instance.map(|t| &t.name),
                self.owner.map(|o| o.name()),
                self.plan.is_some(),
                var,
                plumb_syntax::parser::dump_expr(body)
            );
            let key = (body.span, bindings, context);
            let previous = self
                .cx
                .integrals
                .borrow()
                .get(&key)
                .and_then(|t| t.range(..=hi).next_back())
                .map(|(z, v)| (z.clone(), v.clone()));
            let (start, prefix) = previous.unwrap_or_else(|| (q_zero(), Interval::from_int(0)));
            if &start == hi {
                prefix
            } else {
                let reads = self.cx.row_reads.get();
                let interpolations = self.cx.uncertain_interpolations.get();
                let sum = prefix.add(&integrate_seg(&start, hi)?);
                if reads == self.cx.row_reads.get()
                    && interpolations == self.cx.uncertain_interpolations.get()
                {
                    self.cx
                        .integrals
                        .borrow_mut()
                        .entry(key)
                        .or_default()
                        .insert(hi.clone(), sum.clone());
                }
                sum
            }
        } else {
            integrate_seg(lo, hi)?
        };
        lift(Real::from_interval(iv))
    }

    /// Implicit indexing is licensed by the entire ordered axis, even if a mask
    /// leaves one row. Explicit lookups, indexed cells and folds have their own row.
    fn implicit_row(&self, name: &str) -> EvalResult<(usize, Cow<'_, [Coord]>)> {
        self.cx.row_reads.set(self.cx.row_reads.get() + 1);
        let row = self.row.ok_or_else(|| EvalError::Unbound(NO_ROW.into()))?;
        let index = row.index.ok_or_else(|| EvalError::Unbound(NO_ROW.into()))?;
        let observed = row
            .axes
            .as_deref()
            .ok_or_else(|| EvalError::Unbound(NO_ROW.into()))?;
        let program = self.cx.program;
        let mismatch = || {
            EvalError::AxisMismatch(format!(
                "implicit read of `{name}` does not match the ordered physical rows of `{observed}`"
            ))
        };
        let [source] = program
            .resolved
            .artifacts
            .get(name)
            .ok_or_else(mismatch)?
            .axes
            .as_slice()
        else {
            return Err(mismatch());
        };
        let source = source.dotted();
        let Some(LoadedArtifact::Axes(axis, digest)) = program.artifacts.get(&source) else {
            return Err(mismatch());
        };
        let key = (observed.to_owned(), name.to_owned());
        if !self.cx.checked_row_sources.borrow().contains(&key) {
            let pinned = match program.artifacts.get(name) {
                Some(LoadedArtifact::Table(table, _)) => {
                    table.axis_manifest_sha256.as_ref() == Some(digest)
                        && table
                            .rows
                            .iter()
                            .map(|r| &r.label)
                            .eq(axis.items.iter().map(|r| &r.id))
                }
                Some(LoadedArtifact::Dense(data, ..)) => data.shape == [axis.items.len()],
                _ => false,
            };
            if !pinned || !program.aligned_axes(observed, &source) {
                return Err(mismatch());
            }
            self.cx.checked_row_sources.borrow_mut().insert(key);
        }
        // Equivalent coordinates can be printed in different units. An untyped
        // source column is in its own axis's units, not the consumer's.
        let coords = if observed == source {
            Cow::Borrowed(row.coords.as_slice())
        } else {
            let item = axis.items.get(index).ok_or_else(mismatch)?;
            Cow::Owned(
                super::forward::manifest_coordinates(&program.resolved.units, item)
                    .map_err(EvalError::AxisMismatch)?,
            )
        };
        Ok((index, coords))
    }

    fn cell(&self, base: &Expr, column: &str) -> EvalResult<Real> {
        let ExprKind::Name(path) = &base.kind else {
            return Err("only artifact columns can be indexed".into());
        };
        let name = path.dotted();
        let Some(LoadedArtifact::Table(table, _)) = self.cx.program.artifacts.get(&name) else {
            return Err(EvalError::Unbound(format!("`{name}` {UNBOUND}")));
        };
        let (index, coords) = self.implicit_row(&name)?;
        if let Some(typed) = self.cx.program.typed_tables.get(&name) {
            let (unit, values) = typed
                .columns
                .get(column)
                .ok_or_else(|| format!("`{name}` has no column `{column}`"))?;
            let q = values
                .get(index)
                .ok_or_else(|| format!("`{name}` has no row {index}"))?;
            let scale = crate::num::type_arg_scale(&self.cx.program.resolved.units, unit)
                .ok_or("column unit has no SI scale")?;
            return Ok(Real::Exact(q.clone()).scale_unit(&scale));
        }
        let raw = table
            .rows
            .get(index)
            .and_then(|r| r.values.get(column))
            .ok_or_else(|| format!("`{name}` has no cell `{column}` in row {index}"))?;
        let q = q_from_str(raw).ok_or_else(|| format!("cell `{raw}` is not a number"))?;
        let scale = coords
            .iter()
            .find(|c| c.source_key() == column)
            .map_or(self.cell_scale, |c| &c.unit_scale);
        Ok(Real::Exact(q).scale_unit(scale))
    }

    pub(super) fn truth(&self, e: &Expr, env: &Env<V>) -> EvalResult<Option<bool>> {
        guard_truth(e, false, false, &|expr| self.eval(expr, env))
    }
}

/// Exact per-row slope of an affine transform `var => body`, or `None` when the body is not affine.
pub(super) fn transform_slope(ev: &Ev<'_>, var: &str, body: &Expr) -> EvalResult<Option<Q>> {
    let id = ev.cx.fresh_var();
    let pi_pow = ev.cell_scale.pi_pow;
    let env = Env::from([(var.to_string(), MPoly::var_pi(id, pi_pow))]);
    let poly = match ev.eval::<MPoly>(body, &env) {
        Ok(poly) => poly,
        Err(e @ EvalError::AxisMismatch(_)) => return Err(e),
        Err(_) => return Ok(None),
    };
    if poly.pi_pow().is_some_and(|p| p != pi_pow) {
        return Ok(None);
    }
    Ok(poly.affine_in(id).map(|(_, slope)| slope))
}

fn array<T: Field>(items: Vec<T>) -> EvalResult<T> {
    T::array(items)
        .ok_or_else(|| "vector or matrix is unsupported in this evaluation domain".into())
}

fn vector<T: Field>(value: &T) -> EvalResult<&[T]> {
    value
        .items()
        .filter(|items| items.iter().all(|v| v.items().is_none()))
        .ok_or_else(|| "expected a vector".into())
}

fn dot<T: Field>(u: &T, v: &T) -> EvalResult<T> {
    let (u, v) = (vector(u)?, vector(v)?);
    if u.len() != v.len() {
        return Err("dot product requires equal vector lengths".into());
    }
    let mut products = u.iter().zip(v).map(|(a, b)| a.mul(b).ok_or_else(domain));
    let first = products
        .next()
        .ok_or("dot product requires nonempty vectors")??;
    products.try_fold(first, |sum, term| sum.add(&term?).ok_or_else(domain))
}

pub(super) fn lift<T: Field>(x: Real) -> EvalResult<T> {
    T::lift(&x).ok_or_else(domain)
}

const UNBOUND: &str = "has no value in this comparison";
const NO_ROW: &str = "needs a vector row of a table";

/// An evaluation error that only says a name or table cell is outside this record, not a domain failure.
pub(super) fn is_unbound(err: &EvalError) -> bool {
    matches!(err, EvalError::Unbound(_))
}

pub(super) fn domain() -> EvalError {
    "operation outside its domain in this evaluation".into()
}

/// Evaluated value and physical dimension of a pure candidate constant expression.
#[derive(Clone)]
pub struct ConstVal {
    real: Real,
    dim: Option<DimRatVec>,
}

impl ConstVal {
    pub fn one() -> Self {
        Self {
            real: Real::Exact(q_one()),
            dim: Some(DimRatVec::ZERO),
        }
    }

    pub fn neg(&self) -> Self {
        Self {
            real: self.real.neg(),
            dim: self.dim,
        }
    }

    pub fn add(&self, rhs: &Self) -> Option<Self> {
        let dim = match (self.dim, rhs.dim) {
            (Some(a), Some(b)) if a == b => Some(a),
            (Some(a), Some(_)) if rhs.real.iv().is_zero() => Some(a),
            (Some(_), Some(b)) if self.real.iv().is_zero() => Some(b),
            _ => None,
        };
        Some(Self {
            real: self.real.add(&rhs.real),
            dim,
        })
    }

    pub(crate) fn sub(&self, rhs: &Self) -> Option<Self> {
        let dim = match (self.dim, rhs.dim) {
            (Some(a), Some(b)) if a == b => Some(a),
            (Some(a), Some(_)) if rhs.real.iv().is_zero() => Some(a),
            (Some(_), Some(b)) if self.real.iv().is_zero() => Some(b),
            _ => None,
        };
        Some(Self {
            real: self.real.sub(&rhs.real),
            dim,
        })
    }

    pub fn mul(&self, rhs: &Self) -> Option<Self> {
        let dim = match (self.dim, rhs.dim) {
            (Some(a), Some(b)) => a.checked_add(b),
            _ => None,
        };
        Some(Self {
            real: self.real.mul(&rhs.real),
            dim,
        })
    }

    pub fn div(&self, rhs: &Self) -> Option<Self> {
        let dim = match (self.dim, rhs.dim) {
            (Some(a), Some(b)) => a.checked_sub(b),
            _ => None,
        };
        Some(Self {
            real: self.real.div(&rhs.real)?,
            dim,
        })
    }

    /// Structural constants: exact zero in any unit, or exact dimensionless `±1`, `±2`, `±1/2`.
    pub fn is_structural(&self) -> bool {
        if self.real.iv().is_zero() {
            return true;
        }
        if !self.dim.is_some_and(|d| d.is_zero()) {
            return false;
        }
        match self.real.parts() {
            Some((q, 0)) => {
                let abs = q.abs();
                abs == q_one() || abs == q_int(2) || abs == q_rat(1, 2)
            }
            _ => false,
        }
    }
}

pub type LiteralSite = (plumb_syntax::span::Span, Option<String>);

pub fn literal_site(expr: &Expr, owner: Option<&ResolvedTheory>) -> LiteralSite {
    (expr.span, owner.map(|theory| theory.name.clone()))
}

/// Evaluates `expr` if and only if it is built purely from numeric/quantity literals, arithmetic,
/// pure math builtins, constant `let` bindings, and 0-argument candidate definitions (no free
/// parameters, binders, or library symbols). Records every inlined 0-argument candidate `def` body
/// location and theory instance in `inlined`.
pub fn eval_const_expr(
    program: &ElaboratedProgram,
    owner: Option<&ResolvedTheory>,
    expr: &Expr,
    locals: &BTreeSet<&str>,
    inlined: &mut BTreeSet<LiteralSite>,
) -> Option<ConstVal> {
    use crate::graph::{Lexical, Node, Target, resolve};
    use plumb_syntax::ir::Frac;
    let p = &program.resolved;
    let ctx = Ctx::new(program);
    let one = UnitScale::one();
    let ev = Ev::root(&ctx, None, &one);

    #[allow(clippy::too_many_arguments)]
    fn go<'a>(
        p: &'a ResolvedProgram,
        ev: &Ev<'_>,
        owner: Option<&'a ResolvedTheory>,
        expr: &Expr,
        locals: &BTreeSet<&str>,
        env: &Env<Real>,
        env_dims: &BTreeMap<String, Option<DimRatVec>>,
        active_defs: &mut BTreeSet<LiteralSite>,
        inlined: &mut BTreeSet<LiteralSite>,
    ) -> Option<ConstVal> {
        match &expr.kind {
            ExprKind::Number(_) => Some(ConstVal {
                real: ev.real(expr, &Env::new()).ok()?,
                dim: Some(DimRatVec::ZERO),
            }),
            ExprKind::Quantity { unit, .. } => Some(ConstVal {
                real: ev.real(expr, &Env::new()).ok()?,
                dim: DimRatVec::from_unit_expr(&p.units, unit),
            }),
            ExprKind::Unary { op, operand } => {
                let inner = go(
                    p,
                    ev,
                    owner,
                    operand,
                    locals,
                    env,
                    env_dims,
                    active_defs,
                    inlined,
                )?;
                let real = match op {
                    UnOp::Neg => inner.real.neg(),
                    UnOp::Not => return None,
                };
                Some(ConstVal {
                    real,
                    dim: inner.dim,
                })
            }
            ExprKind::Binary { op, lhs, rhs } => {
                let a = go(
                    p,
                    ev,
                    owner,
                    lhs,
                    locals,
                    env,
                    env_dims,
                    active_defs,
                    inlined,
                )?;
                let b = go(
                    p,
                    ev,
                    owner,
                    rhs,
                    locals,
                    env,
                    env_dims,
                    active_defs,
                    inlined,
                )?;
                match op {
                    BinOp::Add => a.add(&b),
                    BinOp::Sub => a.sub(&b),
                    BinOp::Mul => a.mul(&b),
                    BinOp::Div => a.div(&b),
                    BinOp::Pow => {
                        let real = power(&V::new(a.real), &V::new(b.real.clone()))
                            .ok()?
                            .into_real()
                            .ok()?;
                        let dim = if a.dim.is_some_and(|d| d.is_zero()) {
                            Some(DimRatVec::ZERO)
                        } else if let (Some(d), Some((q, 0))) = (a.dim, b.real.parts())
                            && q.is_integer()
                            && let Some(k) = q.to_integer().to_i32()
                        {
                            d.checked_scale(Frac::from_int(k))
                        } else {
                            None
                        };
                        Some(ConstVal { real, dim })
                    }
                    BinOp::And | BinOp::Or => None,
                }
            }
            ExprKind::Call { callee, args } => {
                let name = callee.builtin_ref()?;
                if !plumb_syntax::ast::MATH_BUILTINS.contains(&name) {
                    return None;
                }
                let vals: Vec<_> = args
                    .iter()
                    .map(|a| {
                        go(
                            p,
                            ev,
                            owner,
                            &a.value,
                            locals,
                            env,
                            env_dims,
                            active_defs,
                            inlined,
                        )
                    })
                    .collect::<Option<_>>()?;
                let reals: Vec<_> = vals.iter().map(|v| V::new(v.real.clone())).collect();
                let real = ev.builtin(name, reals).ok()?.into_real().ok()?;
                let dim = match name {
                    "abs" => vals.first()?.dim,
                    "sqrt" => vals.first()?.dim?.checked_scale(Frac::new(1, 2)),
                    "min" | "max" | "mod" => match (vals.first()?.dim, vals.get(1)?.dim) {
                        (Some(a), Some(b)) if a == b => Some(a),
                        _ => None,
                    },
                    _ => Some(DimRatVec::ZERO),
                };
                Some(ConstVal { real, dim })
            }
            ExprKind::Let { var, value, body } => {
                let val = go(
                    p,
                    ev,
                    owner,
                    value,
                    locals,
                    env,
                    env_dims,
                    active_defs,
                    inlined,
                )?;
                let mut next_env = env.clone();
                next_env.insert(var.text.clone(), val.real);
                let mut next_dims = env_dims.clone();
                next_dims.insert(var.text.clone(), val.dim);
                go(
                    p,
                    ev,
                    owner,
                    body,
                    locals,
                    &next_env,
                    &next_dims,
                    active_defs,
                    inlined,
                )
            }
            ExprKind::Name(path) => {
                if !path.declaration
                    && let [seg] = path.segments.as_slice()
                    && let Some(val) = env.get(&seg.text)
                {
                    return Some(ConstVal {
                        real: val.clone(),
                        dim: env_dims.get(&seg.text).copied().flatten(),
                    });
                }
                if !path.declaration
                    && let [seg] = path.segments.as_slice()
                    && locals.contains(seg.text.as_str())
                {
                    return None;
                }
                let (def, def_owner, mixed) = match resolve(
                    p,
                    Lexical {
                        theory: owner,
                        owner: None,
                    },
                    path,
                    plumb_syntax::ast::NameUse::Value,
                ) {
                    Some(Target::Node(Node::Def(name))) => (&p.defs[&name].def, None, false),
                    Some(Target::Node(Node::TheoryDef(t_name, member))) => {
                        let t = &p.theories[&t_name];
                        (
                            &t.defs[&member],
                            Some(t),
                            p.candidate_mixin_member(t, &member),
                        )
                    }
                    _ => return None,
                };
                if def.guard.is_some()
                    || !def.params.is_empty()
                    || !(mixed || p.candidate_files.contains(&def.body.span.file))
                {
                    return None;
                }
                let site = literal_site(&def.body, def_owner);
                if !active_defs.insert(site.clone()) {
                    return None;
                }
                let empty_locals = BTreeSet::new();
                let res = go(
                    p,
                    ev,
                    def_owner,
                    &def.body,
                    &empty_locals,
                    &Env::new(),
                    &BTreeMap::new(),
                    active_defs,
                    inlined,
                );
                active_defs.remove(&site);
                if res.is_some() {
                    inlined.insert(site);
                }
                res
            }
            _ => None,
        }
    }

    let mut active = BTreeSet::new();
    go(
        p,
        &ev,
        owner,
        expr,
        locals,
        &Env::new(),
        &BTreeMap::new(),
        &mut active,
        inlined,
    )
}
