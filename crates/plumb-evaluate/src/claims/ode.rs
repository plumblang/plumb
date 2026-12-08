//! `ode_residual`: a surrogate certificate for an initial-value problem y' = F(t, y; p).
//!
//! Over every cell of the (t, p) box the residual r = yhat' - F(t, yhat; p) is enclosed in
//! Taylor-model form and must lie in [-eps, eps]. On the tube T = {|y - yhat(t; p)|_inf <= delta}
//! the logarithmic norm mu_inf(dF/dy) = max_i (J_ii + sum_{j != i} |J_ij|) is bounded above by
//! interval evaluation. While the solution stays in T, the error e = y - yhat obeys
//! D+|e| <= mu |e| + eps, so on a slab of width h starting from |e| <= e0
//!   |e(t)| <= (e0 + eps h) max(1, exp(mu h))   and   |e(end)| <= e0 exp(mu h) + eps h max(1, exp(mu h)).
//! A chained bound strictly below delta keeps the solution inside T on the whole interval, so it
//! exists, is unique and stays within delta of the surrogate.

use super::*;
use crate::num::TaylorModel;
use plumb_syntax::ast::Ode;

const ORDER: u8 = 5;
#[doc(hidden)]
pub const MAX_ODE_CELLS: usize = 4_096;

/// The lowered certificate: surrogates, their slopes, right-hand sides, initial defects and Jacobian
/// entries as expressions in the
/// independent variable, the box parameters and (for the Jacobian) the states.
#[doc(hidden)]
pub struct OdeCertificate {
    pub time: String,
    pub params: Vec<String>,
    pub states: Vec<String>,
    /// Cell 0 is the independent variable; the rest follow `params`.
    pub domain: Vec<(Q, Q)>,
    pub surrogates: Vec<Scalar>,
    /// The derivatives of the surrogates along the independent variable.
    pub slopes: Vec<Scalar>,
    /// The right-hand sides, in the independent variable, the parameters and the states.
    pub rhs: Vec<Scalar>,
    /// yhat - y0, read on the face at t0.
    pub defects: Vec<Scalar>,
    /// The radius of the set of initial values around y0, per state.
    pub within: Vec<Q>,
    pub jacobian: Vec<Vec<Scalar>>,
    pub epsilon: Q,
    pub delta: Q,
}

#[doc(hidden)]
#[derive(Debug)]
pub enum OdeVerdict {
    Certified(Box<OdeBounds>),
    /// A certified point where a residual or the initial defect breaks its bound.
    Violated(String),
    /// A point of the box or of the tube where the claim's expressions are undefined.
    Undefined(String),
    Unresolved(String, Option<Box<OdeBounds>>),
}

#[doc(hidden)]
#[derive(Debug, Clone)]
pub struct OdeBounds {
    pub cells: usize,
    pub residual: Q,
    pub defect: Q,
    pub log_norm: Q,
    pub error: Q,
}

type Cell = Vec<Interval>;

struct Along {
    models: Option<Vec<TaylorModel>>,
    ranges: Option<Vec<Interval>>,
}

struct Accepted {
    time: Interval,
    residual: Q,
    log_norm: Q,
}

fn upper_abs(x: &Interval) -> Q {
    x.abs().hi
}

fn midpoint(cell: &[Interval]) -> Vec<Q> {
    cell.iter().map(|x| (&x.lo + &x.hi) / q_int(2)).collect()
}

impl OdeCertificate {
    fn intervals<'c>(
        &'c self,
        cell: &'c [Interval],
        states: &'c [Interval],
    ) -> impl Fn(&str) -> Option<Interval> + 'c {
        move |name| {
            if let Some(i) = self.states.iter().position(|s| s == name) {
                return states.get(i).cloned();
            }
            if name == self.time {
                return cell.first().cloned();
            }
            let i = self.params.iter().position(|p| p == name)?;
            cell.get(i + 1).cloned()
        }
    }

    fn models<'c>(&'c self, cell: &'c [Interval]) -> impl Fn(&str) -> Option<TaylorModel> + 'c {
        move |name| {
            let index = if name == self.time {
                0
            } else {
                self.params.iter().position(|p| p == name)? + 1
            };
            Some(TaylorModel::variable(index, &cell[index], ORDER))
        }
    }

    fn point(&self, cell: &[Interval]) -> Cell {
        midpoint(cell).into_iter().map(Interval::point).collect()
    }

    fn describe(&self, point: &[Interval]) -> String {
        std::iter::once(&self.time)
            .chain(&self.params)
            .zip(point)
            .map(|(name, x)| format!("{} = {}", display_name(name), show(&x.lo)))
            .collect::<Vec<_>>()
            .join(", ")
    }

    /// The enclosure of `value` over the cell: Taylor-model form first, plain intervals second.
    /// Disjoint enclosures cannot both be sound, so they enclose nothing and the cell is split.
    fn enclose(&self, value: &Scalar, cell: &[Interval]) -> Option<Interval> {
        let tm = value.taylor_with(&self.models(cell)).map(|m| m.range());
        let iv = value.interval_with(&self.intervals(cell, &[]));
        match (tm, iv) {
            (Some(a), Some(b)) => a.intersection(&b),
            (a, b) => a.or(b),
        }
    }

    /// The surrogates over the cell as Taylor models and as intersected enclosures, computed once
    /// so the right-hand sides read the states without substituting the surrogates into them.
    fn along(&self, cell: &[Interval]) -> Along {
        let models = self.models(cell);
        let models: Option<Vec<TaylorModel>> = self
            .surrogates
            .iter()
            .map(|s| s.taylor_with(&models))
            .collect();
        let ranges = self
            .surrogates
            .iter()
            .enumerate()
            .map(|(i, s)| {
                let tm = models.as_ref().map(|m| m[i].range());
                match (tm, s.interval_with(&self.intervals(cell, &[]))) {
                    (Some(a), Some(b)) => a.intersection(&b),
                    (a, b) => a.or(b),
                }
            })
            .collect();
        Along { models, ranges }
    }

    /// The residual yhat_i' - F_i(t, yhat) over the cell, in Taylor-model form with the states
    /// bound to the surrogates' models, intersected with its interval enclosure.
    fn residual(&self, i: usize, cell: &[Interval], along: &Along) -> Option<Interval> {
        let tm = along.models.as_ref().and_then(|states| {
            let models = self.models(cell);
            let vars = |name: &str| match self.states.iter().position(|s| s == name) {
                Some(j) => Some(states[j].clone()),
                None => models(name),
            };
            Some(
                self.slopes[i]
                    .taylor_with(&vars)?
                    .sub(&self.rhs[i].taylor_with(&vars)?)
                    .range(),
            )
        });
        let iv = along.ranges.as_ref().and_then(|states| {
            let vars = self.intervals(cell, states);
            Some(
                self.slopes[i]
                    .interval_with(&vars)?
                    .sub(&self.rhs[i].interval_with(&vars)?),
            )
        });
        match (tm, iv) {
            (Some(a), Some(b)) => a.intersection(&b),
            (a, b) => a.or(b),
        }
    }

    fn split(&self, cell: &[Interval]) -> (Cell, Cell) {
        let widest = cell
            .iter()
            .zip(&self.domain)
            .map(|(x, (lo, hi))| {
                // A point axis (`forall k in [1, 1]`) never splits; time always has positive length.
                if lo == hi {
                    q_zero()
                } else {
                    x.width() / (hi - lo)
                }
            })
            .enumerate()
            .fold(
                (0, q_zero()),
                |best, (i, w)| if w > best.1 { (i, w) } else { best },
            )
            .0;
        let mid = (&cell[widest].lo + &cell[widest].hi) / q_int(2);
        let mut lower = cell.to_vec();
        let mut upper = cell.to_vec();
        lower[widest] = Interval::new(cell[widest].lo.clone(), mid.clone());
        upper[widest] = Interval::new(mid, cell[widest].hi.clone());
        (lower, upper)
    }

    fn log_norm(&self, cell: &[Interval], tube: &[Interval]) -> Option<Q> {
        let vars = self.intervals(cell, tube);
        let mut worst: Option<Q> = None;
        for (i, row) in self.jacobian.iter().enumerate() {
            let mut sum = q_zero();
            for (j, entry) in row.iter().enumerate() {
                let value = entry.interval_with(&vars)?;
                sum += if i == j { value.hi } else { upper_abs(&value) };
            }
            worst = Some(worst.map_or(sum.clone(), |w| w.max(sum)));
        }
        worst
    }

    fn tube(&self, along: &Along) -> Option<Vec<Interval>> {
        let radius = Interval::new(-&self.delta, self.delta.clone());
        Some(
            along
                .ranges
                .as_ref()?
                .iter()
                .map(|s| s.add(&radius))
                .collect(),
        )
    }

    /// The largest initial defect over the cell's face at t0, or `None` to split the cell.
    fn initial_defect(&self, cell: &[Interval]) -> Result<Option<Q>, OdeVerdict> {
        let mut face = cell.to_vec();
        face[0] = Interval::point(self.domain[0].0.clone());
        let point = self.point(&face);
        let mut bound = q_zero();
        for ((state, d), within) in self.states.iter().zip(&self.defects).zip(&self.within) {
            let at_point = d.interval_with(&self.intervals(&point, &[]));
            // Some initial value of the set lies |d| + within from the surrogate.
            let reach = &self.delta - within;
            if let Some(value) = &at_point
                && (value.lo > reach || -&value.hi > reach)
            {
                return Err(OdeVerdict::Violated(format!(
                    "the surrogate for `{}` misses an initial value by more than {} at {}",
                    display_name(state),
                    show(&self.delta),
                    self.describe(&point)
                )));
            }
            let Some(range) = self.enclose(d, &face) else {
                if at_point.is_none() {
                    return Err(OdeVerdict::Undefined(format!(
                        "the initial value of `{}` is undefined at {}",
                        display_name(state),
                        self.describe(&point)
                    )));
                }
                return Ok(None);
            };
            bound = bound.max(upper_abs(&range) + within);
        }
        Ok(Some(bound))
    }

    #[doc(hidden)]
    pub fn certify(&self, budget: usize) -> OdeVerdict {
        let epsilon = Interval::new(-&self.epsilon, self.epsilon.clone());
        let mut stack: Vec<Cell> = vec![
            self.domain
                .iter()
                .map(|(lo, hi)| Interval::new(lo.clone(), hi.clone()))
                .collect(),
        ];
        let mut accepted = Vec::new();
        let mut defect = q_zero();
        let mut processed = 0;
        let t0 = self.domain[0].0.clone();
        while let Some(cell) = stack.pop() {
            processed += 1;
            if processed > budget {
                return OdeVerdict::Unresolved(
                    format!(
                        "the work budget of {budget} cells ran out before the residual was enclosed"
                    ),
                    None,
                );
            }
            let point = self.point(&cell);
            let (along, at_point) = (self.along(&cell), self.along(&point));
            let ranges: Option<Vec<Interval>> = (0..self.states.len())
                .map(|i| self.residual(i, &cell, &along))
                .collect();
            let Some(ranges) = ranges else {
                for (i, state) in self.states.iter().enumerate() {
                    if self.residual(i, &point, &at_point).is_none() {
                        return OdeVerdict::Undefined(format!(
                            "the residual of `{}` is undefined at {}",
                            display_name(state),
                            self.describe(&point)
                        ));
                    }
                }
                let (a, b) = self.split(&cell);
                stack.extend([b, a]);
                continue;
            };
            if !ranges
                .iter()
                .all(|r| r.lo >= epsilon.lo && r.hi <= epsilon.hi)
            {
                for (i, state) in self.states.iter().enumerate() {
                    if let Some(value) = self.residual(i, &point, &at_point)
                        && (value.lo > epsilon.hi || value.hi < epsilon.lo)
                    {
                        return OdeVerdict::Violated(format!(
                            "the residual of `{}` at {} lies in [{}, {}], beyond the bound {}",
                            display_name(state),
                            self.describe(&point),
                            show(&value.round_for_measure().lo),
                            show(&value.round_for_measure().hi),
                            show(&self.epsilon)
                        ));
                    }
                }
                let (a, b) = self.split(&cell);
                stack.extend([b, a]);
                continue;
            }
            let tube = self.tube(&along);
            let Some(log_norm) = tube.as_ref().and_then(|tube| self.log_norm(&cell, tube)) else {
                let slice = self.tube(&at_point);
                if slice
                    .as_ref()
                    .and_then(|slice| self.log_norm(&point, slice))
                    .is_none()
                {
                    return OdeVerdict::Undefined(format!(
                        "the right-hand side has no certified Lipschitz bound (a bounded Jacobian) within {} of the surrogate at {}",
                        show(&self.delta),
                        self.describe(&point)
                    ));
                }
                let (a, b) = self.split(&cell);
                stack.extend([b, a]);
                continue;
            };
            if cell[0].lo == t0 {
                match self.initial_defect(&cell) {
                    Ok(Some(bound)) => defect = defect.max(bound),
                    Ok(None) => {
                        let (a, b) = self.split(&cell);
                        stack.extend([b, a]);
                        continue;
                    }
                    Err(verdict) => return verdict,
                }
            }
            accepted.push(Accepted {
                time: cell[0].clone(),
                residual: ranges.iter().map(upper_abs).fold(q_zero(), Q::max),
                log_norm,
            });
        }
        let bounds = gronwall(&accepted, defect, processed);
        match bounds {
            Some(bounds) if bounds.error < self.delta => OdeVerdict::Certified(Box::new(bounds)),
            Some(bounds) => OdeVerdict::Unresolved(
                format!(
                    "the residual holds, but the Grönwall bound {} does not fall below {}",
                    show(&bounds.error),
                    show(&self.delta)
                ),
                Some(Box::new(bounds)),
            ),
            None => OdeVerdict::Unresolved(
                "the Grönwall factor exp(mu h) could not be enclosed".into(),
                None,
            ),
        }
    }
}

/// Chains the slab bounds along t. Each slab takes the largest residual and logarithmic norm of
/// the accepted cells that cover it, uniformly over the parameters.
fn gronwall(accepted: &[Accepted], defect: Q, cells: usize) -> Option<OdeBounds> {
    let mut cuts: Vec<Q> = accepted
        .iter()
        .flat_map(|cell| [cell.time.lo.clone(), cell.time.hi.clone()])
        .collect();
    cuts.sort();
    cuts.dedup();
    let bits = crate::num::interval_bits();
    let mut error = Interval::point(defect.clone());
    let mut worst = defect.clone();
    let mut residual_max = q_zero();
    let mut log_norm_max: Option<Q> = None;
    for slab in cuts.windows(2) {
        let (a, b) = (&slab[0], &slab[1]);
        let covering = accepted
            .iter()
            .filter(|cell| &cell.time.lo <= a && &cell.time.hi >= b);
        let (mut residual, mut log_norm) = (q_zero(), None::<Q>);
        for cell in covering {
            residual = residual.max(cell.residual.clone());
            log_norm =
                Some(log_norm.map_or(cell.log_norm.clone(), |m| m.max(cell.log_norm.clone())));
        }
        let log_norm = log_norm?;
        residual_max = residual_max.max(residual.clone());
        log_norm_max = Some(log_norm_max.map_or(log_norm.clone(), |m| m.max(log_norm.clone())));
        let h = Interval::point(b - a);
        let growth = Interval::point(log_norm).mul(&h).try_exp()?;
        let factor = Interval::new(
            growth.lo.clone().max(q_one()),
            growth.hi.clone().max(q_one()),
        );
        let drift = Interval::point(residual).mul(&h);
        let within = error.add(&drift).mul(&factor);
        worst = worst.max(within.hi);
        error = Interval::point(error.mul(&growth).add(&drift.mul(&factor)).hi).round_outward(bits);
    }
    Some(OdeBounds {
        cells,
        residual: residual_max,
        defect,
        log_norm: log_norm_max?,
        error: worst,
    })
}

// Short integers print exactly; every other value prints as a rounded decimal, in scientific
// notation when small or large, while the receipt measures keep their outward-rounded exact form.
fn show(q: &Q) -> String {
    let exact = crate::num::q_canonical(q);
    if !exact.contains('/') && exact.len() <= 12 {
        return exact;
    }
    let value = q.to_f64().unwrap_or(f64::NAN);
    let trim = |digits: &str| {
        digits
            .trim_end_matches('0')
            .trim_end_matches('.')
            .to_owned()
    };
    if value != 0.0 && !(1e-3..1e6).contains(&value.abs()) {
        let text = format!("{value:.4e}");
        let (mantissa, exponent) = text.split_once('e').unwrap_or((&text, "0"));
        format!("{}e{exponent}", trim(mantissa))
    } else {
        trim(&format!("{value:.6}"))
    }
}

fn display_name(symbol: &str) -> &str {
    symbol
        .strip_prefix("@ode:")
        .unwrap_or(symbol)
        .split('@')
        .next()
        .unwrap_or(symbol)
}

impl OdeCertificate {
    fn disposition(&self, measures: &mut Measures) -> Disposition {
        let record = |measures: &mut Measures, bounds: &OdeBounds| {
            measure(measures, "cells", &q_int(bounds.cells as i128));
            measure(measures, "residual.hi", &bounds.residual);
            measure(measures, "initial_defect.hi", &bounds.defect);
            measure(measures, "log_norm.hi", &bounds.log_norm);
            measure(measures, "error.hi", &bounds.error);
        };
        match self.certify(MAX_ODE_CELLS) {
            OdeVerdict::Certified(bounds) => {
                record(measures, &bounds);
                conditional(&format!(
                    "the residual stays within {} on {} cells, and the logarithmic-norm Grönwall bound keeps the solution within {} < {} of the surrogate",
                    show(&self.epsilon),
                    bounds.cells,
                    show(&bounds.error),
                    show(&self.delta)
                ))
            }
            OdeVerdict::Violated(witness) => conflict(ENCLOSURE, witness),
            OdeVerdict::Undefined(detail) => blocked(RefusalReason::DomainViolation, &detail),
            OdeVerdict::Unresolved(detail, bounds) => {
                if let Some(bounds) = &bounds {
                    record(measures, bounds);
                }
                unresolved(UnresolvedReason::BoundTooLoose, &detail)
            }
        }
    }
}

type Lowered<T> = Result<T, Box<Disposition>>;
/// The `ode` proposition, the scope of its parameter box, the parameters' symbols and bounds.
type OdeBox<'g, 'a> = (&'g Ode, Scope<'a>, Vec<String>, Vec<(Q, Q)>);

impl<'a> Checker<'a> {
    pub(super) fn ode(&self, expand: &Expand<'a>, measures: &mut Measures) -> Option<Disposition> {
        match self.lower_ode(expand) {
            Ok(certificate) => Some(certificate?.disposition(measures)),
            Err(disposition) => Some(*disposition),
        }
    }

    /// The parameter box around the `ode` proposition: its scope, symbols and bounds.
    fn ode_box<'g>(&'g self, expand: &Expand<'a>) -> Lowered<Option<OdeBox<'g, 'a>>> {
        let Goal::Prop(goal) = &self.claim.goal else {
            return Ok(None);
        };
        let mut prop: &Prop = goal;
        let mut scope = Scope {
            parameters: expand.parameter_bindings.clone(),
            ..Scope::default()
        };
        let mut params = Vec::new();
        let mut domain = Vec::new();
        loop {
            match prop {
                Prop::Forall {
                    var,
                    domain: d,
                    body,
                } => {
                    let symbol = format!("@ode:{}@{}", var.text, params.len());
                    let (lo, hi) = self.ode_range(expand, &scope, d)?;
                    bind(&mut scope, &var.text, &symbol, &lo, &hi);
                    params.push(symbol);
                    domain.push((lo, hi));
                    prop = body;
                }
                Prop::Ode(ode) => return Ok(Some((ode, scope, params, domain))),
                _ => {
                    return Err(Box::new(blocked(
                        RefusalReason::Unsupported,
                        "ode_residual takes `forall` boxes around one `ode` proposition",
                    )));
                }
            }
        }
    }

    fn lower_ode(&self, expand: &Expand<'a>) -> Lowered<Option<OdeCertificate>> {
        let Some((ode, scope, params, mut domain)) = self.ode_box(expand)? else {
            return Ok(None);
        };
        let (t0, t1) = self.ode_range(expand, &scope, &ode.domain)?;
        if t0 >= t1 {
            return Err(Box::new(blocked(
                RefusalReason::DomainViolation,
                "the `ode` interval must have positive length",
            )));
        }
        let tolerance = |expr: &Expr| {
            expand
                .scalar(expr, &scope)
                .and_then(|value| value.exact())
                .filter(Signed::is_positive)
        };
        let (Some(epsilon), Some(delta)) = (tolerance(&ode.residual), tolerance(&ode.error)) else {
            return Err(Box::new(blocked(
                RefusalReason::DomainViolation,
                "the residual and error bounds must be positive exact numbers",
            )));
        };
        let within = ode
            .equations
            .iter()
            .map(|eq| match &eq.within {
                Some(expr) => expand
                    .scalar(expr, &scope)
                    .and_then(|value| value.exact())
                    .filter(|q| !q.is_negative()),
                None => Some(q_zero()),
            })
            .collect::<Option<Vec<_>>>()
            .ok_or_else(|| {
                Box::new(blocked(
                    RefusalReason::DomainViolation,
                    "each initial tolerance after `within` must be a nonnegative exact number",
                ))
            })?;
        let initials = ode
            .equations
            .iter()
            .map(|eq| expand.scalar(&eq.initial, &scope))
            .collect::<Option<Vec<_>>>();
        let time = format!("@ode:{}", ode.var.text);
        let mut timed = scope.clone();
        bind(&mut timed, &ode.var.text, &time, &t0, &t1);
        let surrogates = ode
            .equations
            .iter()
            .map(|eq| expand.scalar(&eq.surrogate, &timed))
            .collect::<Option<Vec<_>>>();
        let states: Vec<String> = ode
            .equations
            .iter()
            .map(|eq| format!("@ode:{}", eq.state.text))
            .collect();
        let mut stated = timed.clone();
        for (eq, symbol) in ode.equations.iter().zip(&states) {
            stated.rows.remove(&eq.state.text);
            stated
                .locals
                .insert(eq.state.text.clone(), Scalar::Variable(symbol.clone()));
            Rc::make_mut(&mut stated.intervals).remove(symbol);
        }
        let rhs = ode
            .equations
            .iter()
            .map(|eq| expand.scalar(&eq.rhs, &stated))
            .collect::<Option<Vec<_>>>();
        let (Some(initials), Some(surrogates), Some(rhs)) = (initials, surrogates, rhs) else {
            return if expand.nodes.get() == 0 {
                Err(Box::new(exhausted()))
            } else {
                Ok(None)
            };
        };
        let Some((slopes, defects, jacobian)) =
            lower_system(expand, &time, &states, &surrogates, &rhs, &initials)
        else {
            return Err(Box::new(if expand.nodes.get() == 0 {
                exhausted()
            } else {
                blocked(
                    RefusalReason::Unsupported,
                    "the surrogates and right-hand sides must be differentiable expressions",
                )
            }));
        };
        domain.insert(0, (t0, t1));
        Ok(Some(OdeCertificate {
            time,
            params,
            states,
            domain,
            surrogates,
            slopes,
            rhs,
            defects,
            within,
            jacobian,
            epsilon,
            delta,
        }))
    }

    fn ode_range(
        &self,
        expand: &Expand<'a>,
        scope: &Scope<'a>,
        domain: &Domain,
    ) -> Result<(Q, Q), Box<Disposition>> {
        if matches!(domain, Domain::Family(_)) {
            return Err(Box::new(blocked(
                RefusalReason::Unsupported,
                "ode_residual quantifies over intervals, not tables",
            )));
        }
        let range = Range::from_domain(expand, scope, domain).ok_or_else(|| {
            Box::new(blocked(
                RefusalReason::DomainViolation,
                "interval endpoints must be exact numbers",
            ))
        })?;
        match (range.lo, range.hi) {
            (Some(lo), Some(hi)) if lo <= hi => Ok((lo, hi)),
            (Some(_), Some(_)) => Err(Box::new(blocked(
                RefusalReason::DomainViolation,
                "quantifier interval is empty",
            ))),
            _ => Err(Box::new(blocked(
                RefusalReason::DomainViolation,
                "ode_residual needs a bounded box: every interval must have finite endpoints",
            ))),
        }
    }
}

fn exhausted() -> Disposition {
    unresolved(
        UnresolvedReason::BoundTooLoose,
        "lowering and differentiating the surrogates and right-hand sides exhausted the work budget; use lower-degree surrogates",
    )
}

type System = (Vec<Scalar>, Vec<Scalar>, Vec<Vec<Scalar>>);

/// The surrogates' slopes yhat', the initial defects yhat - y0 and the Jacobian dF/dy.
fn lower_system(
    expand: &Expand<'_>,
    time: &str,
    states: &[String],
    surrogates: &[Scalar],
    rhs: &[Scalar],
    initials: &[Scalar],
) -> Option<System> {
    let mut slopes = Vec::new();
    let mut defects = Vec::new();
    let mut jacobian = Vec::new();
    for ((surrogate, f), initial) in surrogates.iter().zip(rhs).zip(initials) {
        slopes.push(expand.derivative(surrogate, time)?);
        defects.push(Scalar::binary(
            BinOp::Sub,
            surrogate.clone(),
            initial.clone(),
        ));
        jacobian.push(
            states
                .iter()
                .map(|y| expand.derivative(f, y))
                .collect::<Option<Vec<_>>>()?,
        );
    }
    Some((slopes, defects, jacobian))
}

fn bind(scope: &mut Scope<'_>, name: &str, symbol: &str, lo: &Q, hi: &Q) {
    let interval = Interval::new(lo.clone(), hi.clone());
    scope.rows.remove(name);
    scope
        .locals
        .insert(name.to_owned(), Scalar::Variable(symbol.to_owned()));
    Rc::make_mut(&mut scope.ranges).insert(symbol.to_owned(), interval.clone());
    Rc::make_mut(&mut scope.intervals).insert(symbol.to_owned(), interval);
}
