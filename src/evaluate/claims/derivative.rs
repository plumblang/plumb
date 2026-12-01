use super::*;

pub(in crate::evaluate) fn calculus<'p>(
    program: &'p ResolvedProgram,
    theory: Option<&'p str>,
    expr: &Expr,
    locals: impl Iterator<Item = String>,
) -> Option<Scalar> {
    let expand = Expand {
        share_lets: false,
        program,
        bindings: Symbols::new(),
        nodes: Cell::new(32768),
        definitions: Cell::new(128),
    };
    let theory = match theory {
        Some(name) => {
            let params = program
                .theories
                .get(name)?
                .params
                .iter()
                .map(|p| {
                    let n = p.name.text.clone();
                    (n.clone(), Scalar::Variable(format!("@global:{n}")))
                })
                .collect();
            Some(expand.theory(name, params)?)
        }
        None => None,
    };
    let scope = Scope {
        theory,
        locals: locals.map(|n| (n.clone(), Scalar::Variable(n))).collect(),
        ..Scope::default()
    };
    expand.scalar(expr, &scope)
}

/// Theory parameters that remain after exact rational/algebraic simplification of `expr`.
/// Returns `None` when the expression is outside the symbolic fragment so callers can fall back
/// conservatively to syntactic reads without false positives.
pub(crate) fn effective_parameters<'p>(
    program: &'p ResolvedProgram,
    theory: &'p str,
    expr: &Expr,
    binders: impl Iterator<Item = String>,
) -> Option<BTreeSet<String>> {
    fn simplify_deep(s: &Scalar) -> Option<Scalar> {
        let folded = match s {
            Scalar::Integral {
                variable,
                lo,
                hi,
                body,
            } => Scalar::Integral {
                variable: variable.clone(),
                lo: Box::new(simplify_deep(lo)?),
                hi: Box::new(simplify_deep(hi)?),
                body: Box::new(simplify_deep(body)?),
            },
            Scalar::Call(f, args) => Scalar::call(
                f.clone(),
                args.iter().map(simplify_deep).collect::<Option<_>>()?,
            ),
            _ => s.clone(),
        };
        Some(Ratio::of(&folded)?.expression())
    }
    let term = calculus(program, Some(theory), expr, binders)?;
    let simplified = simplify_deep(&term)?;
    let mut used = BTreeSet::new();
    simplified.visit(&mut |node| {
        if let Scalar::Variable(name) = node
            && let Some(param) = name.strip_prefix("@global:")
        {
            used.insert(param.to_owned());
        }
    });
    Some(used)
}

fn bin(op: BinOp, a: Scalar, b: Scalar) -> Scalar {
    Scalar::binary(op, a, b)
}
fn mul(a: Scalar, b: Scalar) -> Scalar {
    bin(BinOp::Mul, a, b)
}
fn sub(a: Scalar, b: Scalar) -> Scalar {
    bin(BinOp::Sub, a, b)
}
fn div(a: Scalar, b: Scalar) -> Scalar {
    bin(BinOp::Div, a, b)
}
fn sum(a: Scalar, b: Scalar) -> Scalar {
    bin(BinOp::Add, a, b)
}
fn neg(a: Scalar) -> Scalar {
    mul(Scalar::int(-1), a)
}
fn square(a: Scalar) -> Scalar {
    bin(BinOp::Pow, a, Scalar::int(2))
}
fn unary(f: Function, x: Scalar) -> Scalar {
    Scalar::call(f, vec![x])
}
fn compare(op: CmpOp, a: Scalar, b: Scalar) -> Scalar {
    Scalar::call(Function::Compare(op), vec![a, b])
}
fn choice(g: Scalar, a: Scalar, b: Scalar) -> Scalar {
    Scalar::call(Function::Choice, vec![g, a, b])
}

fn stable(guard: &Scalar) -> Option<Scalar> {
    match guard {
        Scalar::Number(_) => Some(Scalar::int(1)),
        Scalar::Call(Function::Compare(_), xs) => match xs.as_slice() {
            [a, b] => Some(compare(CmpOp::Ne, a.clone(), b.clone())),
            _ => None,
        },
        Scalar::Call(Function::And | Function::Or, xs) => Some(Scalar::call(
            Function::And,
            xs.iter().map(stable).collect::<Option<_>>()?,
        )),
        Scalar::Call(Function::Not, xs) => stable(xs.first()?),
        _ => None,
    }
}

pub(in crate::evaluate) fn polynomial_integral(
    variable: &str,
    lo: &Scalar,
    hi: &Scalar,
    body: &Scalar,
) -> Option<Scalar> {
    // Normalizing a polynomial cannot justify removing holes in the original integrand.
    if !defined_on(body, &[]) {
        return None;
    }
    let poly = Ratio::of(body)?.into_poly()?;
    let z = Scalar::Variable(variable.to_owned());
    let mut terms = Vec::new();
    for (mut m, c) in poly.0 {
        let n = m.remove(&z).unwrap_or(0) + 1;
        // All remaining factors must be independent of the integration coordinate.
        for term in m.keys() {
            let mut depends = false;
            term.visit(&mut |v| depends |= v == &z);
            if depends {
                return None;
            }
        }
        let k = Scalar::int(i128::from(n));
        let span = sub(
            bin(BinOp::Pow, hi.clone(), k.clone()),
            bin(BinOp::Pow, lo.clone(), k),
        );
        terms.push(mul(
            Poly::term(m, c / q_int(i128::from(n))).expression(),
            span,
        ));
    }
    let bounds_domain = mul(Scalar::int(0), sum(lo.clone(), hi.clone()));
    terms.push(bounds_domain);
    Scalar::balanced(BinOp::Add, terms)
}

impl Expand<'_> {
    pub(super) fn derivative(&self, value: &Scalar, coordinate: &str) -> Option<Scalar> {
        self.check_size(value, 96)?;
        let mut memo = BTreeMap::new();
        let slope = self.slope(value, coordinate, &mut memo)?;
        // Multiplication by zero preserves the domain of the original expression.
        let result = sum(mul(Scalar::int(0), value.clone()), slope);
        self.check_size(&result, 128)?;
        Some(result)
    }

    fn slope(&self, e: &Scalar, x: &str, memo: &mut BTreeMap<Scalar, Scalar>) -> Option<Scalar> {
        Self::spend(&self.nodes)?;
        if let Some(d) = memo.get(e) {
            return self.clone_scalar(d);
        }
        let mut d = |v: &Scalar| self.slope(v, x, memo);
        let one = || Scalar::int(1);
        let zero = || Scalar::int(0);
        let out = match e {
            Scalar::Number(_) | Scalar::Call(Function::Pi | Function::Parsec, _) => zero(),
            Scalar::Variable(n) => Scalar::int(i128::from(n == x)),
            Scalar::Sum(a, b) => sum(d(a)?, d(b)?),
            Scalar::Difference(a, b) => sub(d(a)?, d(b)?),
            Scalar::Product(a, b) => sum(mul(d(a)?, *b.clone()), mul(*a.clone(), d(b)?)),
            Scalar::Quotient(a, b) => div(
                sub(mul(d(a)?, *b.clone()), mul(*a.clone(), d(b)?)),
                square(*b.clone()),
            ),
            Scalar::Power(a, b) => {
                if let Some(k) = b.exact() {
                    if k.is_zero() {
                        zero()
                    } else if k.is_one() {
                        d(a)?
                    } else {
                        mul(
                            mul(
                                Scalar::Number(k.clone()),
                                bin(BinOp::Pow, *a.clone(), Scalar::Number(k - q_one())),
                            ),
                            d(a)?,
                        )
                    }
                } else {
                    mul(
                        e.clone(),
                        sum(
                            mul(d(b)?, unary(Function::Ln, *a.clone())),
                            div(mul(*b.clone(), d(a)?), *a.clone()),
                        ),
                    )
                }
            }
            Scalar::Call(Function::Let(name), args) => {
                let [value, body] = args.as_slice() else {
                    return None;
                };
                let unfolded =
                    self.substitute(body, &Symbols::from([(name.clone(), value.clone())]))?;
                d(&unfolded)?
            }
            Scalar::Call(Function::Choice, args) => {
                let [g, a, b] = args.as_slice() else {
                    return None;
                };
                choice(
                    stable(g)?,
                    choice(g.clone(), d(a)?, d(b)?),
                    Scalar::Unsupported,
                )
            }
            Scalar::Call(f, args) => {
                let [a] = args.as_slice() else { return None };
                let arg = || a.clone();
                let fun = |op| unary(Function::Elementary(op), arg());
                let factor = match f {
                    Function::Elementary(op) => match op {
                        Elementary::Sin => fun(Elementary::Cos),
                        Elementary::Cos => neg(fun(Elementary::Sin)),
                        Elementary::Tan => div(one(), square(fun(Elementary::Cos))),
                        Elementary::Sinh => fun(Elementary::Cosh),
                        Elementary::Cosh => fun(Elementary::Sinh),
                        Elementary::Tanh => div(one(), square(fun(Elementary::Cosh))),
                        Elementary::Atan => div(one(), sum(one(), square(arg()))),
                        Elementary::Asin | Elementary::Acos => {
                            let f = div(one(), unary(Function::Sqrt, sub(one(), square(arg()))));
                            if *op == Elementary::Acos { neg(f) } else { f }
                        }
                    },
                    Function::Exp => e.clone(),
                    Function::Ln => div(one(), arg()),
                    Function::Log10 => div(one(), mul(arg(), unary(Function::Ln, Scalar::int(10)))),
                    Function::Sqrt => div(one(), mul(Scalar::int(2), e.clone())),
                    Function::Abs => div(arg(), e.clone()),
                    _ => return None,
                };
                mul(factor, d(a)?)
            }
            Scalar::Integral {
                variable,
                lo,
                hi,
                body,
            } => {
                let integrated = polynomial_integral(variable, lo, hi, body)?;
                self.check_size(&integrated, 96)?;
                d(&integrated)?
            }
            Scalar::Unsupported => return None,
        };
        self.check_size(&out, 128)?;
        memo.insert(e.clone(), out.clone());
        Some(out)
    }
}
