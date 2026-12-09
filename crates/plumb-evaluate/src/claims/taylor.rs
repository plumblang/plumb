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

type TaylorOp = fn(&TaylorModel, &TaylorModel) -> Option<TaylorModel>;

/// A `let` model with the memo of its body, whose bound name may model differently outside.
struct TaylorLet<'s> {
    model: TaylorModel,
    memo: BTreeMap<&'s Scalar, TaylorModel>,
}

enum TaylorStep<'s> {
    Visit(&'s Scalar, LetScope),
    Memo(&'s Scalar, LetScope),
    Binary(TaylorOp),
    Power(&'s Scalar, LetScope),
    PowerExponent,
    Bind(&'s str, &'s Scalar, LetScope),
    EndLet(usize),
    KeepLast(usize),
    Choose(&'s Scalar, &'s Scalar, LetScope),
    Compare(CmpOp),
    Logic(&'s Function, usize),
    Unary(&'s Function),
}

/// Taylor-model evaluation on heap stacks; the first undefined subterm ends the whole walk.
struct TaylorEvaluation<'a, 'm, 's> {
    vars: &'a dyn Fn(&str) -> Option<TaylorModel>,
    memo: &'m mut BTreeMap<&'s Scalar, TaylorModel>,
    lets: Vec<Binding<'s, TaylorLet<'s>>>,
    steps: Vec<TaylorStep<'s>>,
    values: Vec<TaylorModel>,
}

impl<'s> TaylorEvaluation<'_, '_, 's> {
    fn run(mut self, root: &'s Scalar) -> Option<TaylorModel> {
        self.steps.push(TaylorStep::Visit(root, None));
        while let Some(step) = self.steps.pop() {
            let value = self.step(step)?;
            self.values.extend(value);
        }
        self.values.pop()
    }

    fn memo(&mut self, scope: LetScope) -> &mut BTreeMap<&'s Scalar, TaylorModel> {
        match scope {
            Some(slot) => &mut self.lets[slot].state.memo,
            None => self.memo,
        }
    }

    fn read(&self, scope: LetScope, name: &str) -> Option<TaylorModel> {
        match binding_slot(&self.lets, scope, name) {
            Some(slot) => Some(self.lets[slot].state.model.clone()),
            None => (self.vars)(name),
        }
    }

    fn step(&mut self, step: TaylorStep<'s>) -> Option<Option<TaylorModel>> {
        Some(Some(match step {
            TaylorStep::Visit(node, scope) => return self.visit(node, scope),
            TaylorStep::Memo(node, scope) => {
                let model = self.values.last()?.clone();
                self.memo(scope).insert(node, model);
                return Some(None);
            }
            TaylorStep::Binary(op) => {
                let b = self.values.pop()?;
                op(&self.values.pop()?, &b)?
            }
            TaylorStep::Power(exponent, scope) => {
                let base = self.values.pop()?;
                match exponent.exact() {
                    Some(p) if p.is_integer() => base.pow_int(p.numer().to_i32()?)?,
                    Some(p) => base.pow_rat(p.numer().to_i64()?, p.denom().to_i64()?)?,
                    None => {
                        self.values.push(base);
                        self.steps.extend([
                            TaylorStep::PowerExponent,
                            TaylorStep::Visit(exponent, scope),
                        ]);
                        return Some(None);
                    }
                }
            }
            TaylorStep::PowerExponent => {
                let exponent = self.values.pop()?;
                let base = self.values.pop()?;
                if exponent.is_constant() && exponent.remainder().is_zero() {
                    base.pow_constant(&exponent.range())?
                } else {
                    base.ln()?.mul(&exponent).exp()?
                }
            }
            TaylorStep::Bind(name, body, outer) => {
                let model = self.values.pop()?;
                let slot = self.lets.len();
                self.lets.push(Binding {
                    name,
                    outer,
                    state: TaylorLet {
                        model,
                        memo: BTreeMap::new(),
                    },
                });
                self.steps.extend([
                    TaylorStep::EndLet(slot),
                    TaylorStep::Visit(body, Some(slot)),
                ]);
                return Some(None);
            }
            TaylorStep::EndLet(slot) => {
                self.lets.truncate(slot);
                return Some(None);
            }
            TaylorStep::KeepLast(checks) => {
                let body = self.values.pop()?;
                self.values.truncate(self.values.len().checked_sub(checks)?);
                body
            }
            TaylorStep::Choose(yes, no, scope) => {
                let truth = self.values.pop()?.range();
                if !truth.is_point() {
                    return None;
                }
                let branch = if truth.is_zero() { no } else { yes };
                self.steps.push(TaylorStep::Visit(branch, scope));
                return Some(None);
            }
            TaylorStep::Compare(op) => {
                let b = self.values.pop()?.range();
                let a = self.values.pop()?.range();
                if a.hi >= b.lo && b.hi >= a.lo {
                    return None;
                }
                let truth = a.compare(op, &b)?;
                TaylorModel::constant(&Interval::from_int(i128::from(truth)))
            }
            TaylorStep::Logic(f, count) => {
                let args = self.values.split_off(self.values.len().checked_sub(count)?);
                let args: Vec<Interval> = args.iter().map(TaylorModel::range).collect();
                TaylorModel::constant(&interval_call(f, &args)?)
            }
            TaylorStep::Unary(f) => unary(f, self.values.pop()?)?,
        }))
    }

    fn visit(&mut self, node: &'s Scalar, scope: LetScope) -> Option<Option<TaylorModel>> {
        if let Some(model) = self.memo(scope).get(node) {
            return Some(Some(model.clone()));
        }
        let visit = |e| TaylorStep::Visit(e, scope);
        let leaf = match node {
            Scalar::Number(q) => Some(TaylorModel::constant(&Interval::point(q.clone()))),
            Scalar::Variable(name) => Some(self.read(scope, name)?),
            Scalar::Integral {
                variable,
                lo,
                hi,
                body,
            } => Some(integral(
                variable,
                &lo.exact()?,
                &hi.exact()?,
                body,
                &|name| self.read(scope, name),
            )?),
            Scalar::Call(f @ (Function::Pi | Function::UnitPi), args) if args.is_empty() => {
                Some(TaylorModel::constant(&interval_call(f, &[])?))
            }
            Scalar::Unsupported => return None,
            _ => None,
        };
        if let Some(model) = leaf {
            self.memo(scope).insert(node, model.clone());
            return Some(Some(model));
        }
        self.steps.push(TaylorStep::Memo(node, scope));
        let steps = &mut self.steps;
        let mut binary = |a: &'s Rc<Scalar>, b: &'s Rc<Scalar>, op: TaylorOp| {
            steps.extend([TaylorStep::Binary(op), visit(b), visit(a)]);
        };
        match node {
            Scalar::Sum(a, b) => binary(a, b, |a, b| Some(a.add(b))),
            Scalar::Difference(a, b) => binary(a, b, |a, b| Some(a.sub(b))),
            Scalar::Product(a, b) => binary(a, b, |a, b| Some(a.mul(b))),
            Scalar::Quotient(a, b) => binary(a, b, TaylorModel::div),
            Scalar::Power(a, b) => steps.extend([TaylorStep::Power(b, scope), visit(a)]),
            Scalar::Call(f, args) => match (f, args.as_slice()) {
                (Function::Let(name), [value, body]) => {
                    steps.extend([TaylorStep::Bind(name, body, scope), visit(value)]);
                }
                (Function::CheckDomain, _) => {
                    let (body, checks) = args.split_last()?;
                    steps.extend([TaylorStep::KeepLast(checks.len()), visit(body)]);
                    steps.extend(checks.iter().rev().map(visit));
                }
                (Function::Choice, [g, a, b]) => {
                    steps.extend([TaylorStep::Choose(a, b, scope), visit(g)]);
                }
                (Function::Compare(op), [a, b]) => {
                    steps.extend([TaylorStep::Compare(*op), visit(b), visit(a)]);
                }
                (Function::And | Function::Or | Function::Not, _) => {
                    steps.push(TaylorStep::Logic(f, args.len()));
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
                ) => steps.extend([TaylorStep::Unary(f), visit(a)]),
                _ => return None,
            },
            _ => return None,
        }
        Some(None)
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
        TaylorEvaluation {
            vars,
            memo,
            lets: Vec::new(),
            steps: Vec::new(),
            values: Vec::new(),
        }
        .run(self)
    }
}

#[cfg_attr(debug_assertions, inline(never))]
fn unary(f: &Function, a: TaylorModel) -> Option<TaylorModel> {
    Some(match f {
        Function::Elementary(Elementary::Sin) => a.sin()?,
        Function::Elementary(Elementary::Cos) => a.cos()?,
        Function::Elementary(op) => {
            op.interval(&a.range())?;
            a.compose(|x| op.jet(x))?
        }
        Function::Abs => {
            let range = a.range();
            if !range.lo.is_negative() {
                a
            } else if !range.hi.is_positive() {
                a.neg()
            } else {
                TaylorModel::constant(&range.abs())
            }
        }
        Function::Sqrt => a.sqrt()?,
        Function::Exp => a.exp()?,
        Function::Ln => a.ln()?,
        Function::Log10 => {
            let ln10 = Interval::from_int(10).ln()?;
            a.ln()?.div(&TaylorModel::constant(&ln10))?
        }
        _ => return None,
    })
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
