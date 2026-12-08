//! Taylor models of a claim over one parameter cell, so quantities that share parameters (a
//! quadrature rule and the integral it approximates) keep their correlation instead of widening
//! independently.

use super::*;
use crate::num::TaylorModel;

const ORDER: u8 = 3;
const INITIAL_PANELS: usize = 8;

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
    let model = |value: &Scalar| value.taylor(&models);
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
    fn taylor(&self, vars: &BTreeMap<String, TaylorModel>) -> Option<TaylorModel> {
        let constant = |q: &Q| TaylorModel::constant(&Interval::point(q.clone()));
        match self {
            Self::Number(q) => Some(constant(q)),
            Self::Variable(name) => vars.get(name).cloned(),
            Self::Sum(a, b) => Some(a.taylor(vars)?.add(&b.taylor(vars)?)),
            Self::Difference(a, b) => Some(a.taylor(vars)?.sub(&b.taylor(vars)?)),
            Self::Product(a, b) => Some(a.taylor(vars)?.mul(&b.taylor(vars)?)),
            Self::Quotient(a, b) => a.taylor(vars)?.div(&b.taylor(vars)?),
            Self::Power(a, b) => {
                let base = a.taylor(vars)?;
                match b.exact() {
                    Some(p) => base.pow_rat(p.numer().to_i64()?, p.denom().to_i64()?),
                    None => base.ln()?.mul(&b.taylor(vars)?).exp(),
                }
            }
            Self::Call(f, args) => match (f, args.as_slice()) {
                (Function::Let(name), [value, body]) => {
                    let mut scope = vars.clone();
                    scope.insert(name.clone(), value.taylor(vars)?);
                    body.taylor(&scope)
                }
                (Function::Sqrt, [a]) => a.taylor(vars)?.sqrt(),
                (Function::Exp, [a]) => a.taylor(vars)?.exp(),
                (Function::Ln, [a]) => a.taylor(vars)?.ln(),
                (Function::Abs, [a]) => {
                    let model = a.taylor(vars)?;
                    let range = model.range();
                    if !range.lo.is_negative() {
                        Some(model)
                    } else if !range.hi.is_positive() {
                        Some(model.neg())
                    } else {
                        None
                    }
                }
                _ => None,
            },
            Self::Integral {
                variable,
                lo,
                hi,
                body,
            } => integral(variable, &lo.exact()?, &hi.exact()?, body, vars),
            Self::Unsupported => None,
        }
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
    vars: &BTreeMap<String, TaylorModel>,
) -> Option<TaylorModel> {
    if a == b {
        return Some(TaylorModel::constant(&Interval::from_int(0)));
    }
    if a > b {
        return Some(integral(variable, b, a, body, vars)?.neg());
    }
    let ranges: BTreeMap<&str, Interval> = vars
        .iter()
        .map(|(name, model)| (name.as_str(), model.range()))
        .collect();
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
                let mut scope = vars.clone();
                scope.insert(variable.to_owned(), TaylorModel::constant(&u));
                body.taylor(&scope)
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
                    Some(Jet6::constant(ranges.get(n)?.clone()))
                }
            })?;
            let peano = Interval::point(h.pow(7) / q_int(2800)).mul(&sixth.c[6]);
            remainder = remainder.add(&peano);
        }
        if remainder.width() <= tolerance.width_for(&total.range()) || panels >= 64 {
            return Some(total.widen(&remainder));
        }
        panels *= 2;
    }
}
