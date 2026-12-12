//! `ode_residual`: a surrogate certificate for an initial-value problem y' = F(t, y; p).
//!
//! Errors are measured in the weighted norm E = max_i |e_i| / delta_i of each piece. Over every
//! cell of the (t, p) box the residual r_i = yhat_i' - F_i(t, yhat; p) is enclosed in Taylor-model
//! form and must lie in [-eps_i, eps_i]. On the tube T = {|y_i - yhat_i(t; p)| <= delta_i} the
//! weighted logarithmic norm mu = max_i (J_ii + sum_{j != i} |J_ij| delta_j / delta_i) is bounded
//! above by interval evaluation. While the solution stays in T, D+E <= mu E + rho with
//! rho = max_i |r_i| / delta_i, so on a slab of width h starting from E <= E0
//!   E(end) <= E0 exp(mu h) + rho h phi(mu h), where phi(z) = (exp(z) - 1) / z.
//! A chained bound strictly below 1 keeps the solution inside T on the whole piece, so it exists,
//! is unique and stays within delta of the surrogate. The next piece starts from the end error
//! plus the jump between the surrogates at the knot.

use super::*;
use crate::num::TaylorModel;
use plumb_syntax::ast::Ode;
use std::cell::OnceCell;

const ORDER: u8 = 5;
const MAX_ODE_CELLS: usize = 4_096;
const HULL_SLABS: usize = 16;

/// The lowered certificate. Every cell lists the independent variable first and then `params`;
/// the pieces partition the interval in order.
struct OdeCertificate {
    time: String,
    params: Vec<String>,
    states: Vec<String>,
    /// The parameter box.
    parameters: Vec<(Q, Q)>,
    /// The right-hand sides, in the independent variable, the parameters and the states.
    rhs: Vec<Scalar>,
    /// dF_i/dy_j.
    jacobian: Vec<Vec<Scalar>>,
    /// The radius of the set of initial values around y0, per state.
    within: Vec<Q>,
    pieces: Vec<Piece>,
}

struct Piece {
    span: (Q, Q),
    surrogates: Vec<Scalar>,
    /// The derivatives of the surrogates along the independent variable.
    slopes: Vec<Scalar>,
    /// Which right-hand sides vanish identically on this piece's surrogates.
    zero_rhs: Vec<bool>,
    /// Read at the piece's start: yhat - y0 on the first piece, the jump yhat_k - yhat_{k-1} on
    /// later ones.
    starts: Vec<Scalar>,
    epsilon: Vec<Q>,
    delta: Vec<Q>,
}

// Equal IDs mean equal values wherever both expressions are defined. ID zero denotes
// exact zero. Interning the operands keeps substitution of states and `let`s linear in size.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum OdeTerm<'a> {
    Atom(&'a Scalar),
    Binary(u8, usize, usize),
    Call(&'a Function, Vec<usize>),
}

#[derive(Default)]
struct OdeTerms<'a> {
    ids: BTreeMap<OdeTerm<'a>, usize>,
    names: BTreeMap<&'a str, usize>,
}

impl<'a> OdeTerms<'a> {
    fn id(&mut self, value: &'a Scalar) -> Option<usize> {
        let term = match value {
            Scalar::Number(n) if n.is_zero() => return Some(0),
            Scalar::Number(_) => OdeTerm::Atom(value),
            Scalar::Variable(name) => {
                if let Some(&id) = self.names.get(name.as_str()) {
                    return Some(id);
                }
                OdeTerm::Atom(value)
            }
            Scalar::Sum(a, b)
            | Scalar::Product(a, b)
            | Scalar::Difference(a, b)
            | Scalar::Quotient(a, b)
            | Scalar::Power(a, b) => {
                let (left, right) = (self.id(a)?, self.id(b)?);
                if matches!(value, Scalar::Difference(..)) && left == right
                    || matches!(value, Scalar::Product(..)) && (left == 0 || right == 0)
                    || matches!(value, Scalar::Quotient(..)) && left == 0
                {
                    return Some(0);
                }
                OdeTerm::Binary(value.rank(), left, right)
            }
            Scalar::Call(Function::Let(name), args) => {
                let [binding, body] = args.as_slice() else {
                    return None;
                };
                let binding = self.id(binding)?;
                let saved = self.names.insert(name, binding);
                let result = self.id(body);
                self.names.remove(name.as_str());
                if let Some(id) = saved {
                    self.names.insert(name, id);
                }
                return result;
            }
            // The residual still checks the original, guarded expression on each cell.
            Scalar::Call(Function::CheckDomain, args) => return self.id(args.last()?),
            Scalar::Call(
                f @ (Function::Pi
                | Function::UnitPi
                | Function::Exp
                | Function::Ln
                | Function::Log10
                | Function::Sqrt
                | Function::Elementary(_)),
                args,
            ) => OdeTerm::Call(
                f,
                args.iter().map(|arg| self.id(arg)).collect::<Option<_>>()?,
            ),
            _ => return None,
        };
        let next = self.ids.len() + 1;
        Some(*self.ids.entry(term).or_insert(next))
    }
}

enum OdeVerdict {
    Certified(Vec<PieceBounds>),
    /// A certified point where a residual, an initial value or a knot breaks its bound.
    Violated(String),
    /// A point of the box or of the tube where the claim's expressions are undefined.
    Undefined(String),
    Unresolved(UnresolvedReason, String, Vec<PieceBounds>),
}

/// What one piece certified. Ratios are fractions of each state's error bound on the piece.
#[derive(Debug, Clone)]
struct PieceBounds {
    cells: usize,
    residual: Vec<Q>,
    /// What the piece starts from, per state: |yhat - y0| + within, or the jump plus the previous
    /// piece's end error.
    start: Vec<Q>,
    log_norm: Q,
    error_ratio: Q,
    end_ratio: Q,
}

type Cell = Vec<Interval>;

#[derive(Clone)]
enum Split {
    Widest,
    Residual { axis: usize, state: usize, width: Q },
    Start,
}

struct Along {
    models: Option<Vec<TaylorModel>>,
    ranges: Option<Vec<Interval>>,
}

impl Along {
    // When slope and rate must cancel, use the highest retained pure powers as a
    // proxy for truncation in each direction. Their coefficients include the cell radii.
    fn residual_split(&self, piece: &Piece, residuals: &[Interval], previous: &Split) -> Split {
        let Some((_, axis, state)) = self
            .models
            .iter()
            .flatten()
            .enumerate()
            .filter(|(i, _)| !piece.zero_rhs[*i] && upper_abs(&residuals[*i]) > piece.epsilon[*i])
            .flat_map(|(i, model)| {
                model
                    .terms()
                    .filter(|(powers, _)| powers.last() == Some(&ORDER))
                    .map(move |(powers, c)| (c.abs() / &piece.delta[i], powers.len() - 1, i))
            })
            .max()
        else {
            return Split::Widest;
        };
        let width = residuals[state].width();
        // A large pure term can cancel exactly. Drop the preference for this
        // split if bisecting that axis did not narrow this state's residual.
        if let Split::Residual {
            axis: a,
            state: i,
            width: before,
        } = previous
            && (*a, *i) == (axis, state)
            && width >= *before
        {
            return Split::Widest;
        }
        Split::Residual { axis, state, width }
    }
}

struct Accepted {
    cell: Cell,
    residuals: Vec<Q>,
    /// max_i |r_i| / delta_i over the cell.
    residual: Q,
    log_norm: Q,
    /// The start defect per state, on cells at the piece's start.
    start: Option<Vec<Q>>,
}

fn upper_abs(x: &Interval) -> Q {
    x.abs().hi
}

fn midpoint(cell: &[Interval]) -> Vec<Q> {
    cell.iter().map(|x| (&x.lo + &x.hi) / q_int(2)).collect()
}

fn meet(tm: Option<Interval>, iv: Option<Interval>) -> Option<Interval> {
    // Disjoint enclosures cannot both be sound, so they enclose nothing and the cell is split.
    match (tm, iv) {
        (Some(a), Some(b)) => a.intersection(&b),
        (a, b) => a.or(b),
    }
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

    /// The enclosure of `value` over the cell: Taylor-model form met with plain intervals.
    fn enclose(&self, value: &Scalar, cell: &[Interval]) -> Option<Interval> {
        meet(
            value.taylor_with(&self.models(cell)).map(|m| m.range()),
            value.interval_with(&self.intervals(cell, &[])),
        )
    }

    /// The surrogates over the cell as Taylor models and as met enclosures, computed once so the
    /// right-hand sides read the states without substituting the surrogates into them.
    fn along(&self, piece: &Piece, cell: &[Interval]) -> Along {
        let models = self.models(cell);
        let models: Option<Vec<TaylorModel>> = piece
            .surrogates
            .iter()
            .map(|s| s.taylor_with(&models))
            .collect();
        let ranges = piece
            .surrogates
            .iter()
            .enumerate()
            .map(|(i, s)| {
                meet(
                    models.as_ref().map(|m| m[i].range()),
                    s.interval_with(&self.intervals(cell, &[])),
                )
            })
            .collect();
        Along { models, ranges }
    }

    /// The residual yhat_i' - F_i(t, yhat) over the cell, in Taylor-model form with the states
    /// bound to the surrogates' models, met with its interval enclosure.
    fn residual(
        &self,
        piece: &Piece,
        i: usize,
        cell: &[Interval],
        along: &Along,
    ) -> Option<Interval> {
        // Two copies of the same expression share their Taylor remainder. Only cancel
        // after checking the original rate's domain. Its Jacobian still sees the whole tube.
        if piece.zero_rhs[i]
            && let Some(states) = &along.ranges
            && let Some(rate) = self.rhs[i].interval_with(&self.intervals(cell, states))
        {
            if !rate.contains_zero() {
                return None;
            }
            return self.enclose(&piece.slopes[i], cell);
        }
        let tm = along.models.as_ref().and_then(|states| {
            let models = self.models(cell);
            let vars = |name: &str| match self.states.iter().position(|s| s == name) {
                Some(j) => Some(states[j].clone()),
                None => models(name),
            };
            Some(
                piece.slopes[i]
                    .taylor_with(&vars)?
                    .sub(&self.rhs[i].taylor_with(&vars)?)
                    .range(),
            )
        });
        let iv = along.ranges.as_ref().and_then(|states| {
            let vars = self.intervals(cell, states);
            Some(
                piece.slopes[i]
                    .interval_with(&vars)?
                    .sub(&self.rhs[i].interval_with(&vars)?),
            )
        });
        meet(tm, iv)
    }

    fn split(&self, cell: &[Interval], domain: &[(Q, Q)], split: Split) -> [(Cell, Split); 2] {
        let (mut widest, mut best) = (0, q_zero());
        for (i, (x, (lo, hi))) in cell.iter().zip(domain).enumerate() {
            // Time has no width on the initial or knot face.
            if lo == hi || (i == 0 && matches!(split, Split::Start)) {
                continue;
            }
            let mut width = x.width() / (hi - lo);
            if matches!(split, Split::Residual { axis, .. } if axis == i) {
                // Give this axis four bisections' head start so other axes still shrink.
                width *= q_int(16);
            }
            if width > best {
                (widest, best) = (i, width);
            }
        }
        let mid = (&cell[widest].lo + &cell[widest].hi) / q_int(2);
        let mut lower = cell.to_vec();
        let mut upper = cell.to_vec();
        lower[widest] = Interval::new(cell[widest].lo.clone(), mid.clone());
        upper[widest] = Interval::new(mid, cell[widest].hi.clone());
        let previous = match split {
            Split::Residual { axis, .. } if axis == widest => split,
            _ => Split::Widest,
        };
        [(upper, previous.clone()), (lower, previous)]
    }

    /// The logarithmic norm in the norm max_i |e_i| / delta_i:
    /// max_i (J_ii + sum_{j != i} |J_ij| delta_j / delta_i).
    /// The Jacobian is enclosed on the tube in Taylor-model form, with each state bound to its
    /// surrogate's model plus its own variable over [-delta, delta], so the offset from the
    /// surrogate keeps its dependency, and met with its interval enclosure.
    fn log_norm(&self, piece: &Piece, cell: &[Interval], along: &Along) -> Option<Q> {
        let tube = self.tube(piece, along);
        let widened: Option<Vec<TaylorModel>> = along.models.as_ref().map(|models| {
            models
                .iter()
                .zip(&piece.delta)
                .enumerate()
                .map(|(j, (m, delta))| {
                    let offset = Interval::new(-delta, delta.clone());
                    m.add(&TaylorModel::variable(cell.len() + j, &offset, ORDER))
                })
                .collect()
        });
        let models = self.models(cell);
        let mut worst: Option<Q> = None;
        for (i, row) in self.jacobian.iter().enumerate() {
            let mut sum = q_zero();
            for (j, entry) in row.iter().enumerate() {
                let tm = widened.as_ref().and_then(|states| {
                    let vars = |name: &str| match self.states.iter().position(|s| s == name) {
                        Some(k) => Some(states[k].clone()),
                        None => models(name),
                    };
                    Some(entry.taylor_with(&vars)?.range())
                });
                let iv = tube
                    .as_ref()
                    .and_then(|tube| entry.interval_with(&self.intervals(cell, tube)));
                let mut value = match (tm, iv) {
                    (Some(tm), Some(iv)) => Some(tm.intersection(&iv)?),
                    (tm, iv) => tm.or(iv),
                };
                if self.states.len() == 1
                    && value.as_ref().is_none_or(|v| v.hi.is_positive())
                    && let Some(tube) = &tube
                    && let Some(refined) = self.refine_scalar_slope(cell, &tube[0])
                {
                    value = Some(match value {
                        Some(coarse) => coarse.intersection(&refined)?,
                        None => refined,
                    });
                }
                let value = value?;
                sum += if i == j {
                    value.hi
                } else {
                    upper_abs(&value) * &piece.delta[j] / &piece.delta[i]
                };
            }
            worst = Some(worst.map_or(sum.clone(), |w| w.max(sum)));
        }
        worst
    }

    /// Refining only the state box controls dependency in rational Jacobians even when
    /// time and parameters are already points. Every part of the tube must be enclosed.
    fn refine_scalar_slope(&self, cell: &[Interval], tube: &Interval) -> Option<Interval> {
        const MAX_DEPTH: u8 = 4;
        let slope = |range| {
            let states = [range];
            self.jacobian[0][0].interval_with(&self.intervals(cell, &states))
        };
        if !slope(Interval::point(tube.midpoint()))?.hi.is_negative() {
            return None;
        }
        let mut pending = vec![(tube.clone(), 0)];
        let mut hull: Option<Interval> = None;
        while let Some((range, depth)) = pending.pop() {
            let bound = slope(range.clone());
            if let Some(bound) = bound
                && (depth == MAX_DEPTH || !bound.hi.is_positive())
            {
                hull = Some(hull.map_or_else(|| bound.clone(), |h| h.hull(&bound)));
            } else if depth < MAX_DEPTH && !range.is_point() {
                let mid = range.midpoint();
                pending.push((Interval::new(mid.clone(), range.hi), depth + 1));
                pending.push((Interval::new(range.lo, mid), depth + 1));
            } else {
                return None;
            }
        }
        hull
    }

    /// Each state's hull over the tube around its surrogates on every piece, where the certificate
    /// evaluates the right-hand side, or `None` where a surrogate has no enclosure.
    fn tube_hull(&self) -> Vec<Option<Interval>> {
        let bits = crate::num::interval_bits();
        (0..self.states.len())
            .map(|i| {
                let mut hull: Option<Interval> = None;
                for piece in &self.pieces {
                    let (lo, hi) = &piece.span;
                    let width = (hi - lo) / q_int(HULL_SLABS as i128);
                    for slab in 0..HULL_SLABS {
                        let start = lo + &width * q_int(slab as i128);
                        let cell: Cell =
                            std::iter::once(Interval::new(start.clone(), start + &width))
                                .chain(
                                    self.parameters
                                        .iter()
                                        .map(|(lo, hi)| Interval::new(lo.clone(), hi.clone())),
                                )
                                .collect();
                        let range = self
                            .enclose(&piece.surrogates[i], &cell)?
                            .add(&Interval::new(-&piece.delta[i], piece.delta[i].clone()));
                        hull = Some(match hull {
                            Some(h) => h.hull(&range),
                            None => range,
                        });
                    }
                }
                Some(hull?.round_outward(bits))
            })
            .collect()
    }

    fn tube(&self, piece: &Piece, along: &Along) -> Option<Vec<Interval>> {
        Some(
            along
                .ranges
                .as_ref()?
                .iter()
                .zip(&piece.delta)
                .map(|(s, delta)| s.add(&Interval::new(-delta, delta.clone())))
                .collect(),
        )
    }

    /// The largest start defect per state over the cell's face at the piece's start, plus
    /// `carry`, or `None` to split the cell. On the first piece a point where some initial value
    /// lies beyond the error bound is a conflict; on a later piece, a point where the jump exceeds
    /// the previous piece's certified end error plus this piece's error bound.
    fn start(
        &self,
        k: usize,
        cell: &[Interval],
        carry: &[Q],
    ) -> Result<Option<Vec<Q>>, OdeVerdict> {
        let piece = &self.pieces[k];
        let mut face = cell.to_vec();
        face[0] = Interval::point(piece.span.0.clone());
        let point = self.point(&face);
        let mut bounds = Vec::new();
        let mut can_refine = face[1..].iter().any(|axis| !axis.is_point());
        for (i, (state, d)) in self.states.iter().zip(&piece.starts).enumerate() {
            let at_point = d.interval_with(&self.intervals(&point, &[]));
            if let Some(value) = &at_point {
                let distance = value.abs().lo;
                let beyond = if k == 0 {
                    distance + &carry[i] > piece.delta[i]
                } else {
                    distance - &carry[i] > piece.delta[i]
                };
                if beyond {
                    return Err(OdeVerdict::Violated(if k == 0 {
                        format!(
                            "the surrogate for `{}` misses an initial value by more than {} at {}",
                            display_name(state),
                            show(&piece.delta[i]),
                            self.describe(&point)
                        )
                    } else {
                        format!(
                            "the surrogate for `{}` jumps by more than the certified error of the previous piece plus {} at the knot {}",
                            display_name(state),
                            show(&piece.delta[i]),
                            self.describe(&point)
                        )
                    }));
                }
            }
            let Some(range) = self.enclose(d, &face) else {
                if at_point.is_none() {
                    return Err(OdeVerdict::Undefined(format!(
                        "the {} of `{}` is undefined at {}",
                        if k == 0 { "initial value" } else { "surrogate" },
                        display_name(state),
                        self.describe(&point)
                    )));
                }
                return Ok(None);
            };
            can_refine &=
                at_point.is_some_and(|value| upper_abs(&value) + &carry[i] < piece.delta[i]);
            bounds.push(upper_abs(&range) + &carry[i]);
        }
        // A wide face can miss the strict tube test even with an exact residual.
        // The midpoint only requests subdivision; both children must certify.
        if can_refine && bounds.iter().zip(&piece.delta).any(|(b, d)| b >= d) {
            return Ok(None);
        }
        Ok(Some(bounds))
    }

    fn certify(&self, budget: usize) -> OdeVerdict {
        let mut done: Vec<PieceBounds> = Vec::new();
        let mut used = 0;
        let mut carry = self.within.clone();
        for k in 0..self.pieces.len() {
            let bounds = match self.certify_piece(k, &carry, budget, &mut used) {
                Ok(bounds) => bounds,
                Err(OdeVerdict::Unresolved(reason, detail, _)) => {
                    return OdeVerdict::Unresolved(reason, detail, done);
                }
                Err(verdict) => return verdict,
            };
            let piece = &self.pieces[k];
            let reached = bounds.error_ratio >= q_one();
            carry = piece
                .delta
                .iter()
                .map(|delta| &bounds.end_ratio * delta)
                .collect();
            let worst = bounds.error_ratio.clone();
            done.push(bounds);
            if reached {
                let detail = if self.pieces.len() == 1 && self.states.len() == 1 {
                    format!(
                        "the residual holds, but the Grönwall bound {} does not fall below {}",
                        show(&(&worst * &piece.delta[0])),
                        show(&piece.delta[0])
                    )
                } else {
                    format!(
                        "the residual holds, but the Grönwall bound reaches {} of the error bounds{}",
                        show(&worst),
                        self.on_piece(k)
                    )
                };
                return OdeVerdict::Unresolved(UnresolvedReason::BoundTooLoose, detail, done);
            }
        }
        OdeVerdict::Certified(done)
    }

    fn on_piece(&self, k: usize) -> String {
        if self.pieces.len() == 1 {
            String::new()
        } else {
            let (lo, hi) = &self.pieces[k].span;
            format!(" on the piece [{}, {}]", show(lo), show(hi))
        }
    }

    fn certify_piece(
        &self,
        k: usize,
        carry: &[Q],
        budget: usize,
        used: &mut usize,
    ) -> Result<PieceBounds, OdeVerdict> {
        let piece = &self.pieces[k];
        let domain: Vec<(Q, Q)> = std::iter::once(piece.span.clone())
            .chain(self.parameters.iter().cloned())
            .collect();
        let mut stack: Vec<(Cell, Split)> = vec![(
            domain
                .iter()
                .map(|(lo, hi)| Interval::new(lo.clone(), hi.clone()))
                .collect(),
            Split::Widest,
        )];
        let mut accepted: Vec<Accepted> = Vec::new();
        let mut cells = 0;
        let mut refining = false;
        loop {
            while let Some((cell, previous)) = stack.pop() {
                cells += 1;
                *used += 1;
                if *used > budget {
                    return Err(OdeVerdict::Unresolved(
                        UnresolvedReason::WorkLimit,
                        if refining {
                            format!(
                                "the work budget of {budget} cells ran out while refining the Grönwall bound{}; split into more pieces or narrow the parameter box",
                                self.on_piece(k)
                            )
                        } else {
                            format!(
                                "the work budget of {budget} cells ran out before the residual was enclosed{}; narrow the parameter box or split into more pieces",
                                self.on_piece(k)
                            )
                        },
                        Vec::new(),
                    ));
                }
                let point = self.point(&cell);
                let along = self.along(piece, &cell);
                let at_point = OnceCell::new();
                let at_point = || at_point.get_or_init(|| self.along(piece, &point));
                let ranges: Option<Vec<Interval>> = (0..self.states.len())
                    .map(|i| self.residual(piece, i, &cell, &along))
                    .collect();
                let Some(ranges) = ranges else {
                    for (i, state) in self.states.iter().enumerate() {
                        if self.residual(piece, i, &point, at_point()).is_none() {
                            return Err(OdeVerdict::Undefined(format!(
                                "the residual of `{}` is undefined at {}",
                                display_name(state),
                                self.describe(&point)
                            )));
                        }
                    }
                    stack.extend(self.split(&cell, &domain, Split::Widest));
                    continue;
                };
                if !ranges
                    .iter()
                    .zip(&piece.epsilon)
                    .all(|(r, epsilon)| upper_abs(r) <= *epsilon)
                {
                    for (i, state) in self.states.iter().enumerate() {
                        if let Some(value) = self.residual(piece, i, &point, at_point())
                            && value.abs().lo > piece.epsilon[i]
                        {
                            return Err(OdeVerdict::Violated(format!(
                                "the residual of `{}` at {} lies in [{}, {}], beyond the bound {}",
                                display_name(state),
                                self.describe(&point),
                                show(&value.round_for_measure().lo),
                                show(&value.round_for_measure().hi),
                                show(&piece.epsilon[i])
                            )));
                        }
                    }
                    let split = along.residual_split(piece, &ranges, &previous);
                    stack.extend(self.split(&cell, &domain, split));
                    continue;
                }
                let Some(log_norm) = self.log_norm(piece, &cell, &along) else {
                    if self.log_norm(piece, &point, at_point()).is_none() {
                        return Err(OdeVerdict::Undefined(format!(
                            "the right-hand side has no certified Lipschitz bound (a bounded Jacobian) within the error bound of the surrogate at {}",
                            self.describe(&point)
                        )));
                    }
                    stack.extend(self.split(&cell, &domain, Split::Widest));
                    continue;
                };
                let start = if cell[0].lo == piece.span.0 {
                    match self.start(k, &cell, carry)? {
                        Some(bounds) => Some(bounds),
                        None => {
                            stack.extend(self.split(&cell, &domain, Split::Start));
                            continue;
                        }
                    }
                } else {
                    None
                };
                let residuals: Vec<Q> = ranges.iter().map(upper_abs).collect();
                let residual = residuals
                    .iter()
                    .zip(&piece.delta)
                    .map(|(r, delta)| r / delta)
                    .fold(q_zero(), Q::max);
                accepted.push(Accepted {
                    cell,
                    residuals,
                    residual,
                    log_norm,
                    start,
                });
            }
            let start = accepted.iter().filter_map(|a| a.start.as_ref()).fold(
                vec![q_zero(); self.states.len()],
                |acc, s| {
                    acc.into_iter()
                        .zip(s)
                        .map(|(a, b)| a.max(b.clone()))
                        .collect()
                },
            );
            let start_ratio = start
                .iter()
                .zip(&piece.delta)
                .map(|(s, delta)| s / delta)
                .fold(q_zero(), Q::max);
            let Some((log_norm, error_ratio, end_ratio)) = gronwall(&accepted, start_ratio) else {
                return Err(OdeVerdict::Unresolved(
                    UnresolvedReason::BoundTooLoose,
                    "the Grönwall factor exp(mu h) could not be enclosed".into(),
                    Vec::new(),
                ));
            };
            // Overestimated logarithmic norms on wide cells inflate the chained bound; split the cells
            // whose growth factor exceeds exp(1/2) and chain again.
            if error_ratio >= q_one() {
                let half = q_one() / q_int(2);
                let (steep, flat): (Vec<Accepted>, Vec<Accepted>) = accepted
                    .into_iter()
                    .partition(|a| &a.log_norm * a.cell[0].width() > half);
                accepted = flat;
                if !steep.is_empty() {
                    refining = true;
                    for a in steep {
                        stack.extend(self.split(&a.cell, &domain, Split::Widest));
                    }
                    continue;
                }
            }
            let residual = accepted
                .iter()
                .fold(vec![q_zero(); self.states.len()], |acc, a| {
                    acc.into_iter()
                        .zip(&a.residuals)
                        .map(|(m, r)| m.max(r.clone()))
                        .collect()
                });
            return Ok(PieceBounds {
                cells,
                residual,
                start,
                log_norm,
                error_ratio,
                end_ratio,
            });
        }
    }
}

/// Chains the slab bounds along t from the weighted start error. Each slab takes the largest
/// weighted residual and logarithmic norm of the accepted cells that cover it, uniformly over the
/// parameters. On a slab D+E <= mu E + rho gives E(s) <= E0 exp(mu s) + rho s phi(mu s) with
/// phi(z) = (exp(z) - 1) / z, which is monotone in s, so the slab's largest error is at one end.
/// Returns the largest logarithmic norm, the largest error and the error at the end.
fn gronwall(accepted: &[Accepted], start: Q) -> Option<(Q, Q, Q)> {
    let mut cuts: Vec<Q> = accepted
        .iter()
        .flat_map(|a| [a.cell[0].lo.clone(), a.cell[0].hi.clone()])
        .collect();
    cuts.sort();
    cuts.dedup();
    let bits = crate::num::interval_bits();
    let mut error = start.clone();
    let mut worst = start;
    let mut log_norm_max: Option<Q> = None;
    for slab in cuts.windows(2) {
        let (a, b) = (&slab[0], &slab[1]);
        let covering = accepted
            .iter()
            .filter(|cell| &cell.cell[0].lo <= a && &cell.cell[0].hi >= b);
        let (mut residual, mut log_norm) = (q_zero(), None::<Q>);
        for cell in covering {
            residual = residual.max(cell.residual.clone());
            log_norm =
                Some(log_norm.map_or(cell.log_norm.clone(), |m| m.max(cell.log_norm.clone())));
        }
        let log_norm = log_norm?;
        log_norm_max = Some(log_norm_max.map_or(log_norm.clone(), |m| m.max(log_norm.clone())));
        let h = b - a;
        let z = &log_norm * &h;
        // For a strongly contracting slab, exp(z) is between 0 and exp(-128).
        // The zero lower endpoint also gives phi(z) <= -1/z without cancellation.
        let cut = q_int(-128);
        let growth = if z < cut {
            Interval::new(q_zero(), Interval::point(cut).exp().hi)
        } else {
            Interval::point(z.clone()).try_exp()?
        };
        // phi(z) <= max(1, exp(z)) also holds where the quotient's enclosure is too wide.
        let mut phi = growth.hi.clone().max(q_one());
        if !z.is_zero() {
            let quotient = growth
                .sub(&Interval::point(q_one()))
                .div(&Interval::point(z))?;
            phi = phi.min(quotient.hi);
        }
        let end = Interval::point(&error * &growth.hi + &residual * &h * &phi).round_outward(bits);
        error = end.hi;
        worst = worst.max(error.clone());
    }
    Some((log_norm_max?, worst, error))
}

// Short integers print exactly; every other value prints as a rounded decimal, in scientific
// notation when small or large, while the receipt measures keep their outward-rounded exact form.
pub(super) fn show(q: &Q) -> String {
    let exact = crate::num::q_canonical(q);
    if !exact.contains('/') && exact.len() <= 12 {
        return exact;
    }
    let Some(value) = q.to_f64().filter(|v| v.is_finite()) else {
        let digits = q.numer().abs().to_string().len() as i64 - q.denom().to_string().len() as i64;
        let sign = if q.is_negative() { "-" } else { "" };
        return format!("{sign}~1e{digits}");
    };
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
    fn record(&self, measures: &mut Measures, done: &[PieceBounds]) {
        if done.is_empty() {
            return;
        }
        let cells: usize = done.iter().map(|b| b.cells).sum();
        measure(measures, "cells", &q_int(cells as i128));
        let log_norm = done
            .iter()
            .map(|b| b.log_norm.clone())
            .reduce(Q::max)
            .unwrap_or_else(q_zero);
        measure(measures, "log_norm.hi", &log_norm);
        for (i, state) in self.states.iter().enumerate() {
            let name = display_name(state);
            let residual = done
                .iter()
                .map(|b| b.residual[i].clone())
                .fold(q_zero(), Q::max);
            let error = done
                .iter()
                .zip(&self.pieces)
                .map(|(b, piece)| &b.error_ratio * &piece.delta[i])
                .fold(q_zero(), Q::max);
            measure(measures, &format!("residual.{name}.hi"), &residual);
            measure(measures, &format!("error.{name}.hi"), &error);
            measure(
                measures,
                &format!("initial_defect.{name}.hi"),
                &done[0].start[i],
            );
        }
        if self.pieces.len() > 1 {
            for (k, b) in done.iter().enumerate() {
                measure(
                    measures,
                    &format!("piece.{k}.cells"),
                    &q_int(b.cells as i128),
                );
                measure(
                    measures,
                    &format!("piece.{k}.error_fraction.hi"),
                    &b.error_ratio,
                );
            }
        }
    }

    fn disposition(&self, measures: &mut Measures) -> Disposition {
        match self.certify(MAX_ODE_CELLS) {
            OdeVerdict::Certified(done) => {
                self.record(measures, &done);
                let cells: usize = done.iter().map(|b| b.cells).sum();
                let fraction = done
                    .iter()
                    .map(|b| b.error_ratio.clone())
                    .fold(q_zero(), Q::max);
                let piece = &self.pieces[0];
                let uniform = self.pieces.len() == 1
                    && piece.epsilon.iter().all(|e| e == &piece.epsilon[0])
                    && piece.delta.iter().all(|d| d == &piece.delta[0]);
                conditional(&if uniform {
                    format!(
                        "the residual stays within {} on {cells} cells, and the logarithmic-norm Grönwall bound keeps the solution within {} < {} of the surrogate",
                        show(&piece.epsilon[0]),
                        show(&(&fraction * &piece.delta[0])),
                        show(&piece.delta[0])
                    )
                } else {
                    format!(
                        "the residuals stay within their bounds on {cells} cells{}, and the logarithmic-norm Grönwall bound keeps every state below {} times its error bound",
                        if self.pieces.len() > 1 {
                            format!(" over {} pieces", self.pieces.len())
                        } else {
                            String::new()
                        },
                        show(&fraction)
                    )
                })
            }
            OdeVerdict::Violated(witness) => conflict(ENCLOSURE, witness),
            OdeVerdict::Undefined(detail) => blocked(RefusalReason::DomainViolation, &detail),
            OdeVerdict::Unresolved(reason, detail, done) => {
                self.record(measures, &done);
                unresolved(reason, &detail)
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
        let Some((ode, scope, params, parameters)) = self.ode_box(expand)? else {
            return Ok(None);
        };
        let (t0, t1) = self.ode_range(expand, &scope, &ode.domain)?;
        if t0 >= t1 {
            return Err(Box::new(blocked(
                RefusalReason::DomainViolation,
                "the `ode` interval must have positive length",
            )));
        }
        let exact = |expr: &Expr| expand.scalar(expr, &scope).and_then(|value| value.exact());
        let within = ode
            .equations
            .iter()
            .map(|eq| match &eq.within {
                Some(expr) => exact(expr).filter(|q| !q.is_negative()),
                None => Some(q_zero()),
            })
            .collect::<Option<Vec<_>>>()
            .ok_or_else(|| {
                Box::new(expand.limit().unwrap_or_else(|| {
                    blocked(
                        RefusalReason::DomainViolation,
                        "each initial tolerance after `within` must be a nonnegative exact number",
                    )
                }))
            })?;
        let spans = self.ode_spans(ode, expand, &exact, (&t0, &t1))?;
        let initials = ode
            .equations
            .iter()
            .map(|eq| expand.scalar(&eq.initial, &scope))
            .collect::<Option<Vec<_>>>();
        let time = format!("@ode:{}", ode.var.text);
        let states: Vec<String> = ode
            .equations
            .iter()
            .map(|eq| format!("@ode:{}", eq.state.text))
            .collect();
        let lowering_failed = || match expand.limit() {
            Some(limit) => Err(Box::new(limit)),
            None => Ok(None),
        };
        let Some(initials) = initials else {
            return lowering_failed();
        };
        let not_differentiable = || {
            Box::new(expand.limit().unwrap_or_else(|| {
                blocked(
                    RefusalReason::Unsupported,
                    "the surrogates and right-hand sides must be differentiable expressions",
                )
            }))
        };
        let mut pieces: Vec<Piece> = Vec::new();
        for (piece, span) in ode.pieces.iter().zip(spans) {
            let mut timed = scope.clone();
            bind(&mut timed, &ode.var.text, &time, &span.0, &span.1);
            let mut surrogates = Vec::new();
            let mut epsilon = Vec::new();
            let mut delta = Vec::new();
            for eq in &ode.equations {
                let Some(surrogate) = piece
                    .surrogates
                    .iter()
                    .find(|s| s.state.text == eq.state.text)
                else {
                    return Ok(None);
                };
                let Some(bounds) = Ode::bounds(piece, surrogate) else {
                    return Ok(None);
                };
                let positive = |expr: &Expr| exact(expr).filter(Signed::is_positive);
                let (Some(e), Some(d)) = (positive(&bounds.residual), positive(&bounds.error))
                else {
                    return Err(Box::new(expand.limit().unwrap_or_else(|| {
                        blocked(
                            RefusalReason::DomainViolation,
                            "the residual and error bounds must be positive exact numbers",
                        )
                    })));
                };
                epsilon.push(e);
                delta.push(d);
                let Some(value) = expand.scalar(&surrogate.value, &timed) else {
                    return lowering_failed();
                };
                surrogates.push(value);
            }
            let slopes = surrogates
                .iter()
                .map(|s| expand.derivative(s, &time))
                .collect::<Option<Vec<_>>>()
                .ok_or_else(not_differentiable)?;
            let before = match pieces.last() {
                Some(previous) => &previous.surrogates,
                None => &initials,
            };
            let starts = surrogates
                .iter()
                .zip(before)
                .map(|(s, b)| Scalar::binary(BinOp::Sub, s.clone(), b.clone()))
                .collect();
            pieces.push(Piece {
                span,
                surrogates,
                slopes,
                zero_rhs: Vec::new(),
                starts,
                epsilon,
                delta,
            });
        }
        let mut certificate = OdeCertificate {
            time,
            params,
            states,
            parameters,
            rhs: Vec::new(),
            jacobian: Vec::new(),
            within,
            pieces,
        };
        let (time, states) = (&certificate.time, &certificate.states);
        // Guards in the right-hand side see each state's range over the tube, which is where the
        // certificate evaluates it.
        let hull = certificate.tube_hull();
        let mut stated = scope.clone();
        bind(&mut stated, &ode.var.text, time, &t0, &t1);
        for (index, (eq, symbol)) in ode.equations.iter().zip(states).enumerate() {
            stated.rows.remove(&eq.state.text);
            stated
                .locals
                .insert(eq.state.text.clone(), Scalar::Variable(symbol.clone()));
            Rc::make_mut(&mut stated.intervals).remove(symbol);
            if let Some(range) = &hull[index] {
                Rc::make_mut(&mut stated.ranges).insert(symbol.clone(), range.clone());
            }
        }
        let rhs = ode
            .equations
            .iter()
            .map(|eq| expand.scalar(&eq.rhs, &stated))
            .collect::<Option<Vec<_>>>();
        let Some(rhs) = rhs else {
            return lowering_failed();
        };
        let jacobian = rhs
            .iter()
            .map(|f| {
                states
                    .iter()
                    .map(|y| expand.derivative(f, y))
                    .collect::<Option<Vec<_>>>()
            })
            .collect::<Option<Vec<_>>>()
            .ok_or_else(not_differentiable)?;
        for piece in &mut certificate.pieces {
            let mut terms = OdeTerms::default();
            for (name, surrogate) in certificate.states.iter().zip(&piece.surrogates) {
                if let Some(id) = terms.id(surrogate) {
                    terms.names.insert(name, id);
                }
            }
            piece.zero_rhs = rhs.iter().map(|f| terms.id(f) == Some(0)).collect();
        }
        certificate.rhs = rhs;
        certificate.jacobian = jacobian;
        Ok(Some(certificate))
    }

    /// The pieces' intervals, which must tile [t0, t1] in order with exact endpoints.
    fn ode_spans(
        &self,
        ode: &Ode,
        expand: &Expand<'a>,
        exact: &dyn Fn(&Expr) -> Option<Q>,
        (t0, t1): (&Q, &Q),
    ) -> Lowered<Vec<(Q, Q)>> {
        let mut spans: Vec<(Q, Q)> = Vec::new();
        for piece in &ode.pieces {
            let Some(on) = &piece.on else {
                spans.push((t0.clone(), t1.clone()));
                continue;
            };
            let (Some(lo), Some(hi)) = (exact(&on.lo), exact(&on.hi)) else {
                return Err(Box::new(expand.limit().unwrap_or_else(|| {
                    blocked(
                        RefusalReason::DomainViolation,
                        "the ends of each `on [a, b]` piece must be exact numbers",
                    )
                })));
            };
            let expected = spans.last().map_or(t0, |(_, hi)| hi);
            let fault = if &lo != expected {
                Some(format!(
                    "the piece [{}, {}] should start at {}",
                    show(&lo),
                    show(&hi),
                    show(expected)
                ))
            } else if lo >= hi {
                Some(format!(
                    "the piece [{}, {}] must have positive length",
                    show(&lo),
                    show(&hi)
                ))
            } else {
                None
            };
            if let Some(fault) = fault {
                return Err(Box::new(blocked(
                    RefusalReason::DomainViolation,
                    &format!(
                        "{fault}; the pieces must tile [{}, {}] in order",
                        show(t0),
                        show(t1)
                    ),
                )));
            }
            spans.push((lo, hi));
        }
        match spans.last() {
            Some((_, hi)) if hi == t1 => Ok(spans),
            Some((_, hi)) => Err(Box::new(blocked(
                RefusalReason::DomainViolation,
                &format!(
                    "the pieces end at {} instead of {}; the pieces must tile [{}, {}] in order",
                    show(hi),
                    show(t1),
                    show(t0),
                    show(t1)
                ),
            ))),
            None => Ok(spans),
        }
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
            Box::new(expand.limit().unwrap_or_else(|| {
                blocked(
                    RefusalReason::DomainViolation,
                    "interval endpoints must be exact numbers",
                )
            }))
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

pub(super) fn bind(scope: &mut Scope<'_>, name: &str, symbol: &str, lo: &Q, hi: &Q) {
    let interval = Interval::new(lo.clone(), hi.clone());
    scope.rows.remove(name);
    scope
        .locals
        .insert(name.to_owned(), Scalar::Variable(symbol.to_owned()));
    Rc::make_mut(&mut scope.ranges).insert(symbol.to_owned(), interval.clone());
    Rc::make_mut(&mut scope.intervals).insert(symbol.to_owned(), interval);
}
