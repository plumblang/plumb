use super::*;

pub(crate) fn calculus<'p>(
    program: &'p ResolvedProgram,
    typed_tables: Option<&'p BTreeMap<String, TypedTable>>,
    artifacts: Option<&'p BTreeMap<String, LoadedArtifact>>,
    (lexical, active): (Option<&'p ResolvedTheory>, Option<&'p ResolvedTheory>),
    expr: &Expr,
    locals: CalculusLocals,
    ranges: BTreeMap<String, Interval>,
) -> Result<Scalar, Option<(bool, String)>> {
    let mut scope = locals.scope(program, Rc::new(ranges)).ok_or(None)?;
    scope.theory = lexical;
    scope.parameters = active.map(|decl| Theory {
        decl,
        params: Rc::default(),
    });
    expand_expr(program, typed_tables, artifacts, &scope, expr, false)
}

fn calculus_scope<'p>(
    lexical: Option<&'p ResolvedTheory>,
    active: Option<&'p ResolvedTheory>,
    locals: impl Iterator<Item = String>,
) -> Scope<'p> {
    Scope {
        theory: lexical,
        parameters: active.map(|decl| Theory {
            decl,
            params: Rc::default(),
        }),
        locals: locals.map(|n| (n.clone(), Scalar::Variable(n))).collect(),
        ..Scope::default()
    }
}

fn expand_expr<'p>(
    program: &'p ResolvedProgram,
    typed_tables: Option<&'p BTreeMap<String, TypedTable>>,
    artifacts: Option<&'p BTreeMap<String, LoadedArtifact>>,
    scope: &Scope<'p>,
    expr: &Expr,
    candidate_only: bool,
) -> Result<Scalar, Option<(bool, String)>> {
    let expand = Expand {
        typed_tables,
        artifacts,
        share_lets: false,
        candidate_only,
        check_arguments: Cell::new(false),
        program,
        bindings: Symbols::new(),
        parameter_bindings: None,
        nodes: Cell::new(32768),
        definitions: Cell::new(128),
        guards: GuardChecks::default(),
        track_ranges: program.has_def_guards(),
    };
    let value = if scope.captured_lets.is_empty() {
        expand.scalar(expr, scope)
    } else {
        // Evaluator locals already have distinct coordinates shared by their captured scopes.
        expand
            .expr(expr, scope, 128)
            .filter(|value| expand.check_size(value, 192).is_some())
    };
    if let Some(failure) = expand.guards.failure() {
        return Err(Some(failure));
    }
    value.ok_or(None)
}

fn global_ranges(
    theory: Option<&str>,
    ranges: Option<&BTreeMap<String, Interval>>,
) -> BTreeMap<String, Interval> {
    ranges
        .into_iter()
        .flatten()
        .map(|(name, range)| {
            (
                format!("@param:{}.{name}", theory.unwrap_or("")),
                range.clone(),
            )
        })
        .collect()
}

#[doc(hidden)]
pub fn simplify_deep(s: &Scalar, project_arrays: bool) -> Option<Scalar> {
    deep(s, project_arrays, &mut CallArguments::new())
}

fn deep(s: &Scalar, project_arrays: bool, arguments: &mut CallArguments) -> Option<Scalar> {
    let mut simplify = |s: &Scalar| deep(s, project_arrays, arguments);
    let folded = match s {
        Scalar::Sum(a, b) => Scalar::binary(BinOp::Add, simplify(a)?, simplify(b)?),
        Scalar::Difference(a, b) => Scalar::binary(BinOp::Sub, simplify(a)?, simplify(b)?),
        Scalar::Product(a, b) => Scalar::binary(BinOp::Mul, simplify(a)?, simplify(b)?),
        Scalar::Quotient(a, b) => Scalar::binary(BinOp::Div, simplify(a)?, simplify(b)?),
        Scalar::Power(a, b) => Scalar::binary(BinOp::Pow, simplify(a)?, simplify(b)?),
        Scalar::Integral {
            variable,
            lo,
            hi,
            body,
        } => {
            let lo = simplify(lo)?;
            let hi = simplify(hi)?;
            let body = simplify(body)?;
            if let Some(poly) = polynomial_integral(variable, &lo, &hi, &body) {
                poly
            } else {
                Scalar::Integral {
                    variable: variable.clone(),
                    lo: Rc::new(lo),
                    hi: Rc::new(hi),
                    body: Rc::new(body),
                }
            }
        }
        Scalar::Call(Function::Choice, args) if args.len() == 3 => {
            let g = simplify(&args[0])?;
            let a = simplify(&args[1])?;
            let b = simplify(&args[2])?;
            if a == b {
                a
            } else {
                Scalar::call(Function::Choice, vec![g, a, b])
            }
        }
        Scalar::Call(Function::Index, args)
            if project_arrays
                && let [index, items @ ..] = args.as_slice()
                && let Some(index) = index.exact()
                && let Ok(i) = structured::index(&Interval::point(index), items.len())
                && items
                    .iter()
                    .enumerate()
                    .all(|(j, item)| i == j || defined_on(item, &[])) =>
        {
            simplify(&items[i])?
        }
        Scalar::Call(Function::Len, items)
            if project_arrays && items.iter().all(|item| defined_on(item, &[])) =>
        {
            Scalar::int(items.len() as i128)
        }
        Scalar::Call(f, args) => {
            Scalar::call(f.clone(), args.iter().map(simplify).collect::<Option<_>>()?)
        }
        _ => s.clone(),
    };
    Some(Ratio::normalize_with(&folded, false, arguments)?.expression())
}

#[doc(hidden)]
pub fn simplify_pricing(s: &Scalar) -> Option<Ratio> {
    let simplify = |s| Some(simplify_pricing(s)?.expression());
    let (op, a, b) = match s {
        Scalar::Sum(a, b) => (BinOp::Add, a, b),
        Scalar::Difference(a, b) => (BinOp::Sub, a, b),
        Scalar::Product(a, b) => (BinOp::Mul, a, b),
        Scalar::Quotient(a, b) => (BinOp::Div, a, b),
        Scalar::Power(a, b) => {
            return Ratio::normalize(
                &Scalar::binary(BinOp::Pow, simplify(a)?, simplify(b)?),
                true,
            );
        }
        Scalar::Call(Function::Choice, args) if args.len() == 3 => {
            let guard = simplify(&args[0])?;
            let yes = simplify(&args[1])?;
            let no = simplify(&args[2])?;
            let value = if yes == no {
                yes
            } else {
                Scalar::call(Function::Choice, vec![guard, yes, no])
            };
            return Ratio::normalize(&value, true);
        }
        Scalar::Call(f, args) => {
            let args = args.iter().map(simplify).collect::<Option<_>>()?;
            return Ratio::normalize(&Scalar::call(f.clone(), args), true);
        }
        Scalar::Integral { .. } => return Ratio::of(&simplify_deep(s, false)?),
        _ => return Ratio::of(s),
    };
    let (a, b) = (simplify_pricing(a)?, simplify_pricing(b)?);
    if [&a.num, &a.den, &b.num, &b.den]
        .iter()
        .any(|p| p.0.keys().any(|m| m.values().any(|d| *d > MAX_POWER)))
    {
        // Re-expanding a child would hit the power limit in the general normalizer.
        return None;
    }
    let scalar = |r: &Ratio| r.den.is_one().then(|| r.num.scalar()).flatten();
    if let Some((a, b)) = scalar(&a).zip(scalar(&b)) {
        return Ratio::of(&Scalar::binary(op, Scalar::Number(a), Scalar::Number(b)));
    }
    match op {
        BinOp::Add | BinOp::Sub => a.sum(b, op == BinOp::Sub),
        _ => a.product(b, op == BinOp::Div),
    }
}

/// Theory parameters that remain after exact rational/algebraic simplification of `expr`.
/// Returns `None` when the expression is outside the symbolic fragment so callers can fall back
/// conservatively to syntactic reads without false positives.
#[doc(hidden)]
pub fn effective_parameters<'p>(
    program: &'p ResolvedProgram,
    theory: &'p str,
    expr: &Expr,
    binders: impl Iterator<Item = String>,
    ranges: &BTreeMap<String, Interval>,
) -> Option<BTreeSet<String>> {
    let active = program.theories.get(theory)?;
    let term = calculus(
        program,
        None,
        None,
        (Some(active), Some(active)),
        expr,
        CalculusLocals {
            names: binders.map(|n| (n.clone(), n)).collect(),
            ..Default::default()
        },
        global_ranges(Some(theory), Some(ranges)),
    )
    .ok()?;
    let simplified = simplify_deep(&term, true)?;
    let mut used = BTreeSet::new();
    simplified.visit(&mut |node| {
        let parameter = match node {
            Scalar::Variable(name) => parameter_symbol(name),
            Scalar::Call(Function::Parameter(owner, member), _) => {
                Some((owner.as_str(), member.as_str()))
            }
            _ => None,
        };
        if let Some((owner, member)) = parameter
            && program
                .theories
                .get(owner)
                .is_some_and(|t| program.supplies_parameter(active, t, member))
        {
            used.insert(member.to_owned());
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
                && let Some((q, 0)) = b.exact_pi(&Symbols::new())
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
            lo: Rc::new(shield_high_powers(lo)),
            hi: Rc::new(shield_high_powers(hi)),
            body: Rc::new(shield_high_powers(body)),
        },
        _ => s.clone(),
    }
}

/// Expands a candidate expression into rational/algebraic normal form (inlining candidate `let`s
/// and candidate `def`s while keeping library symbols opaque) and inserts every distinct
/// non-structural rational coefficient or constant subterm into `out`.
pub fn collect_non_structural_terms<'p>(
    program: &'p ResolvedProgram,
    theory: Option<&'p str>,
    expr: &Expr,
    binders: impl Iterator<Item = String>,
    ranges: Option<&BTreeMap<String, Interval>>,
    out: &mut BTreeSet<String>,
) -> bool {
    type Seen = BTreeMap<Scalar, u32>;
    fn walk(
        s: &Scalar,
        out: &mut BTreeSet<String>,
        seen: &mut Seen,
        depth: u32,
        normalized_calls: bool,
    ) {
        let Some(depth) = depth.checked_sub(1) else {
            return;
        };
        // Repeated subterms add nothing unless they now have more depth to explore.
        if seen.get(s).is_some_and(|explored| *explored >= depth) {
            return;
        }
        seen.insert(s.clone(), depth);
        if !has_free_symbol(s) {
            if let Some((q, pi_pow)) = s.exact_pi(&Symbols::new())
                && (q.is_zero() || (pi_pow == 0 && is_structural_rational(&q)))
            {
                return;
            }
            out.insert(format!("{s:?}"));
            return;
        }
        let visit = |s, out: &mut BTreeSet<String>, seen: &mut Seen| {
            walk(s, out, seen, depth, normalized_calls)
        };
        if let Some(ratio) = Ratio::normalize(s, normalized_calls) {
            for (monomial, coeff) in ratio.num.0.iter().chain(ratio.den.0.iter()) {
                if !is_structural_rational(coeff) {
                    out.insert(format!("coeff:{}", q_canonical(&coeff.abs())));
                }
                for atom in monomial.keys() {
                    if !has_free_symbol(atom) {
                        visit(atom, out, seen);
                        continue;
                    }
                    match atom {
                        Scalar::Call(_, args) => {
                            for arg in args {
                                visit(arg, out, seen);
                            }
                        }
                        Scalar::Power(a, b) => {
                            visit(a, out, seen);
                            visit(b, out, seen);
                        }
                        Scalar::Integral { lo, hi, body, .. } => {
                            visit(lo, out, seen);
                            visit(hi, out, seen);
                            visit(body, out, seen);
                        }
                        Scalar::Sum(a, b)
                        | Scalar::Difference(a, b)
                        | Scalar::Product(a, b)
                        | Scalar::Quotient(a, b) => {
                            visit(a, out, seen);
                            visit(b, out, seen);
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
                visit(a, out, seen);
                visit(b, out, seen);
            }
            Scalar::Call(_, args) => {
                for arg in args {
                    visit(arg, out, seen);
                }
            }
            Scalar::Integral { lo, hi, body, .. } => {
                visit(lo, out, seen);
                visit(hi, out, seen);
                visit(body, out, seen);
            }
            Scalar::Number(_) | Scalar::Variable(_) | Scalar::Unsupported => {}
        }
    }

    let theory = theory.and_then(|n| program.theories.get(n));
    let mut scope = calculus_scope(theory, theory, binders);
    scope.ranges = Rc::new(global_ranges(theory.map(|t| t.name.as_str()), ranges));
    let Ok(term) = expand_expr(program, None, None, &scope, expr, true) else {
        return false;
    };
    let shielded = shield_high_powers(&term);
    let mut scalar_only = true;
    shielded.visit_while(&mut |node| {
        scalar_only &= node.items().is_none();
        scalar_only
    });
    let fast = scalar_only
        .then(|| simplify_pricing(&shielded))
        .flatten()
        .map(|r| r.expression());
    if let Some(simplified) = fast.or_else(|| simplify_deep(&shielded, false)) {
        walk(&simplified, out, &mut Seen::new(), 128, true);
        true
    } else {
        walk(&shielded, out, &mut Seen::new(), 128, false);
        false
    }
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

pub(crate) fn polynomial_integral(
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

// The guard's value is discarded. Only its domain must persist as the coordinate varies.
fn guard_has_open_domain(check: &Scalar, coordinate: &str) -> bool {
    match check {
        Scalar::Sum(a, b) | Scalar::Difference(a, b) | Scalar::Product(a, b) => {
            guard_has_open_domain(a, coordinate) && guard_has_open_domain(b, coordinate)
        }
        Scalar::Call(Function::CheckDomain, args) => args
            .iter()
            .all(|arg| guard_has_open_domain(arg, coordinate)),
        _ => {
            let mut varies = false;
            check.visit_while(&mut |node| {
                varies |= matches!(node, Scalar::Variable(name) if name == coordinate);
                !varies
            });
            !varies || defined_on(check, &[])
        }
    }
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
            Scalar::Number(_) | Scalar::Call(Function::Pi | Function::UnitPi, _) => zero(),
            Scalar::Variable(n) => Scalar::int(i128::from(n == x)),
            Scalar::Sum(a, b) => sum(d(a)?, d(b)?),
            Scalar::Difference(a, b) => sub(d(a)?, d(b)?),
            Scalar::Product(a, b) => {
                sum(mul(d(a)?, Scalar::clone(b)), mul(Scalar::clone(a), d(b)?))
            }
            Scalar::Quotient(a, b) => div(
                sub(mul(d(a)?, Scalar::clone(b)), mul(Scalar::clone(a), d(b)?)),
                square(Scalar::clone(b)),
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
                                bin(BinOp::Pow, Scalar::clone(a), Scalar::Number(k - q_one())),
                            ),
                            d(a)?,
                        )
                    }
                } else {
                    mul(
                        e.clone(),
                        sum(
                            mul(d(b)?, unary(Function::Ln, Scalar::clone(a))),
                            div(mul(Scalar::clone(b), d(a)?), Scalar::clone(a)),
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
            Scalar::Call(Function::Index, args) => {
                let (index, items) = args.split_first()?;
                let i = structured::index(&Interval::point(index.exact()?), items.len()).ok()?;
                d(&items[i])?
            }
            Scalar::Call(Function::Len, _) => zero(),
            Scalar::Call(Function::CheckDomain, args) => {
                let (body, checks) = args.split_last()?;
                if !checks.iter().all(|check| guard_has_open_domain(check, x)) {
                    return None;
                }
                let mut guarded = checks.to_vec();
                guarded.push(d(body)?);
                Scalar::Call(Function::CheckDomain, guarded)
            }
            Scalar::Call(Function::TableError(_), _) => e.clone(),
            // Equal arguments are a kink: their derivative is left undefined.
            Scalar::Call(f @ (Function::Max | Function::Min), args) => {
                let [a, b] = args.as_slice() else {
                    return None;
                };
                let op = if *f == Function::Max {
                    CmpOp::Gt
                } else {
                    CmpOp::Lt
                };
                let first = compare(op, a.clone(), b.clone());
                choice(
                    stable(&first)?,
                    choice(first, d(a)?, d(b)?),
                    Scalar::Unsupported,
                )
            }
            // Static selections are lowered before differentiation. A varying selection
            // needs a proof of local constancy before its derivative is defined.
            Scalar::Call(
                Function::Lookup(_) | Function::RowIndex(_) | Function::IntegerFold(..),
                _,
            ) => {
                return None;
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
                if let Some(integrated) = polynomial_integral(variable, lo, hi, body) {
                    self.check_size(&integrated, 96)?;
                    d(&integrated)?
                } else {
                    // Leibniz rule; a fixed limit adds no term. Quadrature of the differentiated
                    // integrand fails wherever it is undefined, including at an unstable guard.
                    let moving = |limit: &Scalar, rate: Scalar| {
                        if rate.number().is_some_and(|q| q.is_zero()) {
                            return Some(Scalar::int(0));
                        }
                        let symbols = Symbols::from([(variable.clone(), limit.clone())]);
                        Some(mul(self.substitute(body, &symbols)?, rate))
                    };
                    let inner = Scalar::Integral {
                        variable: variable.clone(),
                        lo: lo.clone(),
                        hi: hi.clone(),
                        body: Rc::new(d(body)?),
                    };
                    sub(sum(inner, moving(hi, d(hi)?)?), moving(lo, d(lo)?)?)
                }
            }
            Scalar::Unsupported => return None,
        };
        self.check_size(&out, 128)?;
        memo.insert(e.clone(), out.clone());
        Some(out)
    }
}
