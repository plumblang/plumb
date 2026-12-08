//! Taylor models of claim expressions over one cell of their variables, so quantities that share
//! parameters (a quadrature rule and the integral it approximates) keep their correlation instead
//! of widening independently.

use super::*;
use crate::num::TaylorModel;

const ORDER: u8 = 3;
const INITIAL_PANELS: usize = 8;
const MAX_TAYLOR_PANELS: usize = 64;

/// The comparison over the whole cell from Taylor models of each link: `Holds` when every link
/// holds throughout, `Fails` when one link fails throughout.
pub(super) fn certificate(
    comparison: &Comparison,
    vars: &BTreeMap<String, Interval>,
) -> Certificate {
    let models: BTreeMap<String, TaylorModel> = vars
        .iter()
        .enumerate()
        .map(|(index, (name, range))| (name.clone(), TaylorModel::variable(index, range, ORDER)))
        .collect();
    let vars = |name: &str| models.get(name).cloned();
    let mut memo = BTreeMap::new();
    let mut model = |value| Scalar::taylor_memo(value, &vars, &mut memo);
    let mut left = model(&comparison.first);
    let mut all_hold = true;
    for (op, rhs) in &comparison.links {
        let right = model(rhs);
        let certificate = match (&left, &right, op) {
            (_, _, CmpOp::Eq | CmpOp::Ne) | (None, ..) | (_, None, _) => Certificate::Unknown,
            (Some(lhs), Some(rhs), op) => {
                interval_comparison(&lhs.sub(rhs).range(), *op, &Interval::from_int(0))
            }
        };
        match certificate {
            Certificate::Fails => return Certificate::Fails,
            Certificate::Unknown => all_hold = false,
            Certificate::Holds => {}
        }
        left = right;
    }
    if all_hold {
        Certificate::Holds
    } else {
        Certificate::Unknown
    }
}

impl Scalar {
    pub(super) fn taylor_with(
        &self,
        vars: &dyn Fn(&str) -> Option<TaylorModel>,
    ) -> Option<TaylorModel> {
        self.taylor_memo(vars, &mut BTreeMap::new())
    }

    fn taylor_memo<'s>(
        &'s self,
        vars: &dyn Fn(&str) -> Option<TaylorModel>,
        memo: &mut BTreeMap<&'s Scalar, TaylorModel>,
    ) -> Option<TaylorModel> {
        if let Some(model) = memo.get(self) {
            return Some(model.clone());
        }
        let model = match self {
            Self::Number(q) => TaylorModel::constant(&Interval::point(q.clone())),
            Self::Variable(name) => vars(name)?,
            Self::Sum(a, b) => Self::taylor_binary(a, b, vars, memo, |a, b| Some(a.add(b)))?,
            Self::Difference(a, b) => Self::taylor_binary(a, b, vars, memo, |a, b| Some(a.sub(b)))?,
            Self::Product(a, b) => Self::taylor_binary(a, b, vars, memo, |a, b| Some(a.mul(b)))?,
            Self::Quotient(a, b) => Self::taylor_binary(a, b, vars, memo, TaylorModel::div)?,
            Self::Power(a, b) => Self::taylor_power(a, b, vars, memo)?,
            Self::Call(f, args) => Self::taylor_call(f, args, vars, memo)?,
            Self::Integral {
                variable,
                lo,
                hi,
                body,
            } => integral(variable, &lo.exact()?, &hi.exact()?, body, vars)?,
            Self::Unsupported => return None,
        };
        memo.insert(self, model.clone());
        Some(model)
    }

    #[cfg_attr(debug_assertions, inline(never))]
    fn taylor_binary<'s>(
        a: &'s Self,
        b: &'s Self,
        vars: &dyn Fn(&str) -> Option<TaylorModel>,
        memo: &mut BTreeMap<&'s Scalar, TaylorModel>,
        op: fn(&TaylorModel, &TaylorModel) -> Option<TaylorModel>,
    ) -> Option<TaylorModel> {
        op(&a.taylor_memo(vars, memo)?, &b.taylor_memo(vars, memo)?)
    }

    #[cfg_attr(debug_assertions, inline(never))]
    fn taylor_power<'s>(
        a: &'s Self,
        b: &'s Self,
        vars: &dyn Fn(&str) -> Option<TaylorModel>,
        memo: &mut BTreeMap<&'s Scalar, TaylorModel>,
    ) -> Option<TaylorModel> {
        let base = a.taylor_memo(vars, memo)?;
        match b.exact() {
            Some(p) if p.is_integer() => base.pow_int(p.numer().to_i32()?),
            Some(p) => base.pow_rat(p.numer().to_i64()?, p.denom().to_i64()?),
            None => {
                let exponent = b.taylor_memo(vars, memo)?;
                if exponent.is_constant() && exponent.remainder().is_zero() {
                    base.pow_constant(&exponent.range())
                } else {
                    base.ln()?.mul(&exponent).exp()
                }
            }
        }
    }

    #[cfg_attr(debug_assertions, inline(never))]
    fn taylor_call<'s>(
        f: &Function,
        args: &'s [Self],
        vars: &dyn Fn(&str) -> Option<TaylorModel>,
        memo: &mut BTreeMap<&'s Scalar, TaylorModel>,
    ) -> Option<TaylorModel> {
        Some(match (f, args) {
            (Function::Let(name), [value, body]) => {
                let value = value.taylor_memo(vars, memo)?;
                body.taylor_with(&|n| {
                    if n == name {
                        Some(value.clone())
                    } else {
                        vars(n)
                    }
                })?
            }
            (Function::CheckDomain, _) => {
                let (body, checks) = args.split_last()?;
                for check in checks {
                    check.taylor_memo(vars, memo)?;
                }
                body.taylor_memo(vars, memo)?
            }
            (Function::Choice, [g, a, b]) => {
                let truth = g.taylor_memo(vars, memo)?.range();
                if !truth.is_point() {
                    return None;
                }
                if truth.is_zero() { b } else { a }.taylor_memo(vars, memo)?
            }
            (Function::Compare(op), [a, b]) => {
                let (a, b) = (
                    a.taylor_memo(vars, memo)?.range(),
                    b.taylor_memo(vars, memo)?.range(),
                );
                if a.hi >= b.lo && b.hi >= a.lo {
                    return None;
                }
                let truth = a.compare(*op, &b)?;
                TaylorModel::constant(&Interval::from_int(i128::from(truth)))
            }
            (Function::And | Function::Or | Function::Not, _) => {
                let values = args
                    .iter()
                    .map(|a| Some(a.taylor_memo(vars, memo)?.range()))
                    .collect::<Option<Vec<_>>>()?;
                TaylorModel::constant(&interval_call(f, &values)?)
            }
            (
                Function::Elementary(_)
                | Function::Abs
                | Function::Sqrt
                | Function::Exp
                | Function::Ln
                | Function::Log10,
                [a],
            ) => a.taylor_unary(f, vars, memo)?,
            (Function::Pi | Function::UnitPi, []) => TaylorModel::constant(&interval_call(f, &[])?),
            _ => return None,
        })
    }

    #[cfg_attr(debug_assertions, inline(never))]
    fn taylor_unary<'s>(
        &'s self,
        f: &Function,
        vars: &dyn Fn(&str) -> Option<TaylorModel>,
        memo: &mut BTreeMap<&'s Scalar, TaylorModel>,
    ) -> Option<TaylorModel> {
        Some(match (f, self) {
            (Function::Elementary(op), a) => {
                let a = a.taylor_memo(vars, memo)?;
                match op {
                    Elementary::Sin => a.sin()?,
                    Elementary::Cos => a.cos()?,
                    _ => {
                        op.interval(&a.range())?;
                        a.compose(|x| op.jet(x))?
                    }
                }
            }
            (Function::Abs, a) => {
                let a = a.taylor_memo(vars, memo)?;
                let range = a.range();
                if !range.lo.is_negative() {
                    a
                } else if !range.hi.is_positive() {
                    a.neg()
                } else {
                    TaylorModel::constant(&range.abs())
                }
            }
            (Function::Sqrt, a) => a.taylor_memo(vars, memo)?.sqrt()?,
            (Function::Exp, a) => a.taylor_memo(vars, memo)?.exp()?,
            (Function::Ln, a) => a.taylor_memo(vars, memo)?.ln()?,
            (Function::Log10, a) => {
                let ln10 = Interval::from_int(10).ln()?;
                a.taylor_memo(vars, memo)?
                    .ln()?
                    .div(&TaylorModel::constant(&ln10))?
            }
            _ => return None,
        })
    }
}

/// Composite three-point Gauss-Legendre over `[a, b]`: the node sums are Taylor models in the cell's
/// parameters and each panel adds its Peano remainder `(h^7 / 2800) * f^(6)` enclosed over the whole
/// cell. Panels double while the remainders exceed the standard quadrature tolerance.
fn integral(
    variable: &str,
    a: &Q,
    b: &Q,
    body: &Scalar,
    vars: &dyn Fn(&str) -> Option<TaylorModel>,
) -> Option<TaylorModel> {
    if a == b {
        return Some(TaylorModel::constant(&Interval::from_int(0)));
    }
    if a > b {
        return Some(integral(variable, b, a, body, vars)?.neg());
    }
    let rule = crate::num::GaussLegendre3::new()?;
    let (w_edge, w_mid) = (q_rat(5, 9), q_rat(8, 9));
    let tolerance = QuadTolerance::standard();
    let mut panels = INITIAL_PANELS;
    loop {
        if !crate::num::spend_quadrature_panels(panels) {
            return None;
        }
        let h = (b - a) / q_int(panels as i128);
        let mut total = TaylorModel::constant(&Interval::from_int(0));
        let mut remainder = Interval::from_int(0);
        for i in 0..panels {
            let x0 = a + &h * q_int(i as i128);
            let x1 = &x0 + &h;
            let half = Interval::point(&h / q_int(2));
            let mid = Interval::point((&x0 + &x1) / q_int(2));
            let delta = half.mul(&rule.node_offset);
            let at = |u: Interval| {
                body.taylor_with(&|n| {
                    if n == variable {
                        Some(TaylorModel::constant(&u))
                    } else {
                        vars(n)
                    }
                })
            };
            let nodes = at(mid.sub(&delta))?
                .add(&at(mid.add(&delta))?)
                .scale(&w_edge)
                .add(&at(mid.clone())?.scale(&w_mid));
            total = total.add(&nodes.mul(&TaylorModel::constant(&half)));
            let u = Jet6::var(Interval::new(x0, x1));
            let sixth = body.jet_with(&|n| {
                if n == variable {
                    Some(u.clone())
                } else {
                    Some(Jet6::constant(vars(n)?.range()))
                }
            })?;
            let peano = Interval::point(h.pow(7) / q_int(2800)).mul(&sixth.c[6]);
            remainder = remainder.add(&peano);
        }
        if remainder.width() <= tolerance.width_for(&total.range()) || panels >= MAX_TAYLOR_PANELS {
            return Some(total.widen(&remainder));
        }
        panels *= 2;
    }
}
