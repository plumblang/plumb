use super::*;

pub(in crate::evaluate) fn calculus<'p>(
    program: &'p ResolvedProgram,
    typed_tables: Option<&'p BTreeMap<String, TypedTable>>,
    theory: Option<&'p str>,
    active: Option<&'p str>,
    expr: &Expr,
    locals: impl Iterator<Item = String>,
) -> Option<Scalar> {
    expand_expr(program, typed_tables, theory, active, expr, locals, false)
}

fn expand_expr<'p>(
    program: &'p ResolvedProgram,
    typed_tables: Option<&'p BTreeMap<String, TypedTable>>,
    theory: Option<&'p str>,
    active: Option<&'p str>,
    expr: &Expr,
    locals: impl Iterator<Item = String>,
    candidate_only: bool,
) -> Option<Scalar> {
    let mut expand = Expand {
        typed_tables,
        share_lets: false,
        candidate_only,
        program,
        active_theory: None,
        bindings: Symbols::new(),
        nodes: Cell::new(32768),
        definitions: Cell::new(128),
    };
    expand.active_theory = match active {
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
        theory: match theory {
            Some(name) => Some(expand.theory(name, Symbols::new())?),
            None => None,
        },
        locals: locals.map(|n| (n.clone(), Scalar::Variable(n))).collect(),
        ..Scope::default()
    };
    expand.scalar(expr, &scope)
}

fn simplify_deep(s: &Scalar) -> Option<Scalar> {
    let folded = match s {
        Scalar::Sum(a, b) => Scalar::binary(BinOp::Add, simplify_deep(a)?, simplify_deep(b)?),
        Scalar::Difference(a, b) => {
            Scalar::binary(BinOp::Sub, simplify_deep(a)?, simplify_deep(b)?)
        }
        Scalar::Product(a, b) => Scalar::binary(BinOp::Mul, simplify_deep(a)?, simplify_deep(b)?),
        Scalar::Quotient(a, b) => Scalar::binary(BinOp::Div, simplify_deep(a)?, simplify_deep(b)?),
        Scalar::Power(a, b) => Scalar::binary(BinOp::Pow, simplify_deep(a)?, simplify_deep(b)?),
        Scalar::Integral {
            variable,
            lo,
            hi,
            body,
        } => {
            let lo = simplify_deep(lo)?;
            let hi = simplify_deep(hi)?;
            let body = simplify_deep(body)?;
            if let Some(poly) = polynomial_integral(variable, &lo, &hi, &body) {
                poly
            } else {
                Scalar::Integral {
                    variable: variable.clone(),
                    lo: Box::new(lo),
                    hi: Box::new(hi),
                    body: Box::new(body),
                }
            }
        }
        Scalar::Call(Function::Choice, args) if args.len() == 3 => {
            let g = simplify_deep(&args[0])?;
            let a = simplify_deep(&args[1])?;
            let b = simplify_deep(&args[2])?;
            if a == b {
                a
            } else {
                Scalar::call(Function::Choice, vec![g, a, b])
            }
        }
        Scalar::Call(f, args) => Scalar::call(
            f.clone(),
            args.iter().map(simplify_deep).collect::<Option<_>>()?,
        ),
        _ => s.clone(),
    };
    Some(Ratio::of(&folded)?.expression())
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
    let term = calculus(program, None, Some(theory), Some(theory), expr, binders)?;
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

fn is_structural_rational(q: &Q) -> bool {
    if q.is_zero() {
        return true;
    }
    let abs = q.abs();
    abs == q_one() || abs == q_int(2) || abs == q_rat(1, 2)
}

fn has_free_symbol(s: &Scalar) -> bool {
    match s {
        Scalar::Variable(_) | Scalar::Call(Function::Pi, _) => true,
        // Parameterized library calls with constant-only arguments (e.g. `scale(scale(1))`)
        // are constant expressions and must be priced rather than treated as free symbols.
        Scalar::Call(Function::Parameter(..), args) => {
            args.is_empty() || args.iter().any(has_free_symbol)
        }
        Scalar::Call(_, args) => args.iter().any(has_free_symbol),
        Scalar::Sum(a, b)
        | Scalar::Difference(a, b)
        | Scalar::Product(a, b)
        | Scalar::Quotient(a, b)
        | Scalar::Power(a, b) => has_free_symbol(a) || has_free_symbol(b),
        Scalar::Integral { lo, hi, body, .. } => {
            has_free_symbol(lo) || has_free_symbol(hi) || has_free_symbol(body)
        }
        Scalar::Number(_) | Scalar::Unsupported => false,
    }
}

/// Keeps symbolic powers with integer exponent `|n| >= 3` unexpanded so `Ratio::of` does not
/// synthesize extra binomial coefficients (e.g. `(1 + z)^4` charges only `4`, not `4` and `6`).
fn shield_high_powers(s: &Scalar) -> Scalar {
    match s {
        Scalar::Power(a, b) => {
            let a = shield_high_powers(a);
            let b = shield_high_powers(b);
            if has_free_symbol(&a)
                && let Some((q, 0)) = b.exact_pc(&Symbols::new())
                && q.is_integer()
                && q.abs() >= q_int(3)
            {
                return Scalar::call(Function::Opaque("pow".into()), vec![a, b]);
            }
            Scalar::binary(BinOp::Pow, a, b)
        }
        Scalar::Sum(a, b) => {
            Scalar::binary(BinOp::Add, shield_high_powers(a), shield_high_powers(b))
        }
        Scalar::Difference(a, b) => {
            Scalar::binary(BinOp::Sub, shield_high_powers(a), shield_high_powers(b))
        }
        Scalar::Product(a, b) => {
            Scalar::binary(BinOp::Mul, shield_high_powers(a), shield_high_powers(b))
        }
        Scalar::Quotient(a, b) => {
            Scalar::binary(BinOp::Div, shield_high_powers(a), shield_high_powers(b))
        }
        Scalar::Call(f, args) => {
            Scalar::call(f.clone(), args.iter().map(shield_high_powers).collect())
        }
        Scalar::Integral {
            variable,
            lo,
            hi,
            body,
        } => Scalar::Integral {
            variable: variable.clone(),
            lo: Box::new(shield_high_powers(lo)),
            hi: Box::new(shield_high_powers(hi)),
            body: Box::new(shield_high_powers(body)),
        },
        _ => s.clone(),
    }
}

/// Expands a candidate expression into rational/algebraic normal form (inlining candidate `let`s
/// and candidate `def`s while keeping library symbols opaque) and inserts every distinct
/// non-structural rational coefficient or constant subterm into `out`.
pub(crate) fn collect_non_structural_terms<'p>(
    program: &'p ResolvedProgram,
    theory: Option<&'p str>,
    expr: &Expr,
    binders: impl Iterator<Item = String>,
    out: &mut BTreeSet<String>,
) {
    fn walk(s: &Scalar, out: &mut BTreeSet<String>, depth: u32) {
        let Some(depth) = depth.checked_sub(1) else {
            return;
        };
        if !has_free_symbol(s) {
            if let Some((q, pc)) = s.exact_pc(&Symbols::new())
                && (q.is_zero() || (pc == 0 && is_structural_rational(&q)))
            {
                return;
            }
            out.insert(format!("{s:?}"));
            return;
        }
        if let Some(ratio) = Ratio::of(s) {
            for (monomial, coeff) in ratio.num.0.iter().chain(ratio.den.0.iter()) {
                if !is_structural_rational(coeff) {
                    out.insert(format!("coeff:{}", q_canonical(&coeff.abs())));
                }
                for atom in monomial.keys() {
                    if !has_free_symbol(atom) {
                        walk(atom, out, depth);
                        continue;
                    }
                    match atom {
                        Scalar::Call(_, args) => {
                            for arg in args {
                                walk(arg, out, depth);
                            }
                        }
                        Scalar::Power(a, b) => {
                            walk(a, out, depth);
                            walk(b, out, depth);
                        }
                        Scalar::Integral { lo, hi, body, .. } => {
                            walk(lo, out, depth);
                            walk(hi, out, depth);
                            walk(body, out, depth);
                        }
                        Scalar::Sum(a, b)
                        | Scalar::Difference(a, b)
                        | Scalar::Product(a, b)
                        | Scalar::Quotient(a, b) => {
                            walk(a, out, depth);
                            walk(b, out, depth);
                        }
                        Scalar::Number(_) | Scalar::Variable(_) | Scalar::Unsupported => {}
                    }
                }
            }
            return;
        }
        match s {
            Scalar::Sum(a, b)
            | Scalar::Difference(a, b)
            | Scalar::Product(a, b)
            | Scalar::Quotient(a, b)
            | Scalar::Power(a, b) => {
                walk(a, out, depth);
                walk(b, out, depth);
            }
            Scalar::Call(_, args) => {
                for arg in args {
                    walk(arg, out, depth);
                }
            }
            Scalar::Integral { lo, hi, body, .. } => {
                walk(lo, out, depth);
                walk(hi, out, depth);
                walk(body, out, depth);
            }
            Scalar::Number(_) | Scalar::Variable(_) | Scalar::Unsupported => {}
        }
    }

    let Some(term) = expand_expr(program, None, theory, theory, expr, binders, true) else {
        return;
    };
    let shielded = shield_high_powers(&term);
    let simplified = simplify_deep(&shielded).unwrap_or(shielded);
    walk(&simplified, out, 128);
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
