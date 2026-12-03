use super::*;

pub(super) fn rational_claim(
    method: &str,
    problems: &[Problem],
    measures: &mut Measures,
) -> Option<Disposition> {
    let mut maximum: Option<Q> = None;
    let mut failure: Option<String> = None;
    let mut key = "value";
    for problem in problems {
        if !problem.bounds.is_empty() {
            return None;
        }
        let (value, holds, witness) = problem.comparison.exact(&Symbols::new())?;
        if let Some(value) = value {
            maximum = Some(maximum.map_or_else(|| value.clone(), |max| max.max(value.clone())));
        }
        if problem.comparison.first_is_mod
            && method == "exact_rational"
            && matches!(problem.comparison.links.first(), Some((CmpOp::Eq, _)))
        {
            key = "residual";
        }
        if !holds {
            failure =
                Some(failure.map_or_else(|| witness.clone(), |first| first.min(witness.clone())));
        }
    }
    if let Some(value) = maximum {
        measure(measures, key, &value);
    }
    Some(match failure {
        Some(witness) => conflict(EXACT, witness),
        None => conditional("the exact rational comparisons hold on the declared inputs"),
    })
}

pub(super) enum WitnessPoints {
    Bound(Symbols),
    Missing,
    Outside,
}

pub(super) fn witness_points(bounds: &[BoundVariable], witnesses: &Symbols) -> WitnessPoints {
    let mut points = Symbols::new();
    for bound in bounds {
        let Some(value) = witnesses.get(&bound.name) else {
            return WitnessPoints::Missing;
        };
        if !value.number().is_some_and(|q| bound.range.contains(q)) {
            return WitnessPoints::Outside;
        }
        points.insert(bound.symbol.clone(), value.clone());
    }
    WitnessPoints::Bound(points)
}

pub(super) fn witness_claim(
    verb: Option<Verb>,
    problems: &[Problem],
    witnesses: &Symbols,
    measures: &mut Measures,
) -> Option<Disposition> {
    let [problem] = problems else { return None };
    let existential = problem.has_exists();
    if existential
        && problem
            .bounds
            .iter()
            .any(|bound| bound.kind == QuantifierKind::Forall)
    {
        return None;
    }
    let points = match witness_points(&problem.bounds, witnesses) {
        WitnessPoints::Bound(points) => points,
        WitnessPoints::Missing => {
            return Some(blocked(
                RefusalReason::MissingAssumption,
                "a quantified variable has no declared witness",
            ));
        }
        WitnessPoints::Outside => {
            return Some(blocked(
                RefusalReason::DomainViolation,
                "the witness lies outside the quantified domain",
            ));
        }
    };
    let (value, holds, failure) = problem.comparison.exact(&points)?;
    if let Some(value) = value {
        measure(measures, "value", &value);
    }
    Some(if !(holds || existential || verb == Some(Verb::Supports)) {
        let detail = if points.is_empty() {
            failure
        } else {
            format!(
                "{failure} at {}",
                coordinate_witness(&point_intervals(&points))
            )
        };
        conflict(EXACT, detail)
    } else if holds && (existential || (verb.is_none() && problem.bounds.is_empty())) {
        conditional("the declared witness satisfies the comparison")
    } else {
        unresolved(
            UnresolvedReason::OptimizerInconclusive,
            "the declared witness does not establish the requested result",
        )
    })
}

pub(super) fn symbolic_claim(
    verb: Option<Verb>,
    problems: &[Problem],
    witnesses: &Symbols,
) -> Option<Disposition> {
    if verb == Some(Verb::Conflicts) {
        let [problem] = problems else { return None };
        let points = match witness_points(&problem.bounds, witnesses) {
            WitnessPoints::Bound(points) => points,
            WitnessPoints::Outside => {
                return Some(blocked(
                    RefusalReason::DomainViolation,
                    "the witness lies outside the quantified domain",
                ));
            }
            WitnessPoints::Missing => {
                return probe_conflict(problem).map(|witness| conflict(EXACT, witness));
            }
        };
        return match check_points(&problem.comparison, &points)? {
            (Certificate::Fails, witness) => Some(conflict(EXACT, witness)),
            _ => None,
        };
    }
    let mut proven = true;
    for problem in problems {
        for (left, op, right) in problem.comparison.pairs() {
            proven &= prove_pair(left, op, right, &problem.bounds) == Some(());
        }
        if !proven && let Some(witness) = probe_conflict(problem) {
            return Some(conflict(EXACT, witness));
        }
    }
    proven.then(|| conditional("the algebraic comparisons hold throughout the declared domains"))
}

pub(super) fn prove_pair(
    left: &Scalar,
    op: CmpOp,
    right: &Scalar,
    bounds: &[BoundVariable],
) -> Option<()> {
    let (lhs, rhs) = match op {
        CmpOp::Lt | CmpOp::Le => (right, left),
        _ => (left, right),
    };
    if !defined_on(lhs, bounds) || !defined_on(rhs, bounds) {
        return None;
    }
    if let (Some(a), Some(b)) = (interval_on(left, bounds), interval_on(right, bounds))
        && interval_comparison(&a, op, &b) == Certificate::Holds
    {
        return Some(());
    }
    if rhs.number().is_some_and(Zero::is_zero)
        && matches!(lhs, Scalar::Call(Function::Exp, _))
        && matches!(
            op,
            CmpOp::Gt | CmpOp::Lt | CmpOp::Ge | CmpOp::Le | CmpOp::Ne
        )
    {
        return Some(());
    }
    let mut budget = MAX_LOWERING_NODES;
    let lhs = guarded_normal_form(lhs, bounds, &mut budget)?;
    let rhs = guarded_normal_form(rhs, bounds, &mut budget)?;
    let ratio = Ratio::difference(&lhs, &rhs)?;
    for eliminate in [Elementary::Sin, Elementary::Cos] {
        let num = reduce_circular_squares(&ratio.num, eliminate);
        let den = reduce_circular_squares(&ratio.den, eliminate);
        if (num.is_some() || den.is_some())
            && prove_ratio_sign(
                &Ratio {
                    num: num.unwrap_or_else(|| ratio.num.clone()),
                    den: den.unwrap_or_else(|| ratio.den.clone()),
                },
                op,
                bounds,
            )
        {
            return Some(());
        }
    }
    prove_ratio_sign(&ratio, op, bounds).then_some(())
}

fn prove_ratio_sign(ratio: &Ratio, op: CmpOp, bounds: &[BoundVariable]) -> bool {
    if ratio.den.is_zero() {
        return false;
    }
    if ratio.num.is_zero() {
        return matches!(op, CmpOp::Eq | CmpOp::Le | CmpOp::Ge);
    }
    if op == CmpOp::Eq {
        return false;
    }
    let strict = matches!(op, CmpOp::Lt | CmpOp::Gt | CmpOp::Ne);
    let has_sign = |negative| {
        let sign = if negative { q_int(-1) } else { q_one() };
        prove_poly_sign(&ratio.den.scale(sign.clone()), bounds, false)
            && prove_poly_sign(&ratio.num.scale(sign), bounds, strict)
    };
    has_sign(false)
        || has_sign(true)
        || (op == CmpOp::Ne && {
            prove_poly_sign(&ratio.num, bounds, true)
                || prove_poly_sign(&ratio.num.scale(q_int(-1)), bounds, true)
        })
}

// Both inputs to this normalization have already been proved defined on the whole domain.
fn guarded_normal_form(e: &Scalar, bounds: &[BoundVariable], budget: &mut usize) -> Option<Scalar> {
    *budget = budget.checked_sub(1)?;
    let norm = |v: &Scalar, budget: &mut usize| guarded_normal_form(v, bounds, budget);
    let binary =
        |op, a, b, budget: &mut usize| Some(Scalar::binary(op, norm(a, budget)?, norm(b, budget)?));
    match e {
        Scalar::Sum(a, b) => binary(BinOp::Add, a, b, budget),
        Scalar::Difference(a, b) => binary(BinOp::Sub, a, b, budget),
        Scalar::Product(a, b) => binary(BinOp::Mul, a, b, budget),
        Scalar::Quotient(a, b) => binary(BinOp::Div, a, b, budget),
        Scalar::Power(a, k) => {
            let a = norm(a, budget)?;
            let k = norm(k, budget)?;
            if let Some(n) = k
                .number()
                .and_then(integer)
                .filter(|n| n.unsigned_abs() <= MAX_POWER && n % 2 == 0)
            {
                return Some(guarded_even_power(a, n));
            }
            Some(Scalar::binary(BinOp::Pow, a, k))
        }
        Scalar::Call(Function::Index, args)
            if let [index, items @ ..] = args.as_slice()
                && let Some(index) = index.exact()
                && let Ok(i) = structured::index(&Interval::point(index), items.len()) =>
        {
            norm(&items[i], budget)
        }
        Scalar::Call(Function::Len, args) => Some(Scalar::int(args.len() as i128)),
        Scalar::Call(Function::CheckDomain, args) => norm(args.last()?, budget),
        Scalar::Call(f, args) => {
            if let [Scalar::Call(inner, args)] = args.as_slice()
                && matches!(
                    (f, inner),
                    (Function::Exp, Function::Ln) | (Function::Ln, Function::Exp)
                )
                && let [value] = args.as_slice()
            {
                return norm(value, budget);
            }
            let args = args
                .iter()
                .map(|a| norm(a, budget))
                .collect::<Option<Vec<_>>>()?;
            if let [a] = args.as_slice() {
                match (f, a) {
                    (Function::Elementary(op), a) if op.circular() => {
                        return normalize_circular(*op, a);
                    }
                    (Function::Exp, a) => return normalize_exp(a),
                    (Function::Ln, a) => return normalize_log(a, bounds, budget),
                    (Function::Sqrt, Scalar::Power(u, k)) if k.number() == Some(&q_int(2)) => {
                        return Some(if prove_scalar_sign(u, bounds, false) {
                            *u.clone()
                        } else {
                            Scalar::call(Function::Abs, vec![*u.clone()])
                        });
                    }
                    (Function::Abs, u) if prove_scalar_sign(u, bounds, false) => {
                        return Some(u.clone());
                    }
                    _ => {}
                }
            }
            Some(Scalar::call(f.clone(), args))
        }
        _ => Some(e.clone()),
    }
}

const MAX_LINEAR_PARTS: usize = 12;
const MAX_ANGLE_MULTIPLE: i32 = 6;

// Split only linear combinations of real arguments, with bounded integer multiplicities.
fn linear_parts(value: &Scalar) -> Option<Vec<(i32, Scalar)>> {
    fn collect(value: &Scalar, multiple: i32, parts: &mut Vec<(i32, Scalar)>) -> Option<()> {
        match value {
            Scalar::Sum(a, b) | Scalar::Difference(a, b) => {
                let sign = if matches!(value, Scalar::Sum(..)) {
                    1
                } else {
                    -1
                };
                collect(a, multiple, parts)?;
                collect(b, sign * multiple, parts)
            }
            Scalar::Product(a, b)
                if let Some((scale, term)) = a
                    .number()
                    .map(|k| (k, b))
                    .or_else(|| b.number().map(|k| (k, a))) =>
            {
                if let Some(k) =
                    integer(scale).filter(|k| k.unsigned_abs() <= MAX_ANGLE_MULTIPLE as u32)
                {
                    let multiple = multiple.checked_mul(k)?;
                    if multiple.unsigned_abs() > MAX_ANGLE_MULTIPLE as u32 {
                        return None;
                    }
                    return collect(term, multiple, parts);
                }
                let start = parts.len();
                let sign = if scale.is_negative() { -1 } else { 1 };
                collect(term, sign * multiple, parts)?;
                for (_, part) in &mut parts[start..] {
                    *part = Scalar::binary(BinOp::Mul, Scalar::Number(scale.abs()), part.clone());
                }
                Some(())
            }
            Scalar::Quotient(a, b) => {
                let start = parts.len();
                collect(a, multiple, parts)?;
                for (_, part) in &mut parts[start..] {
                    *part = Scalar::binary(BinOp::Div, part.clone(), *b.clone());
                }
                Some(())
            }
            _ => {
                if parts.len() == MAX_LINEAR_PARTS {
                    return None;
                }
                parts.push((multiple, value.clone()));
                Some(())
            }
        }
    }
    let mut parts = Vec::new();
    collect(value, 1, &mut parts)?;
    Some(parts)
}

type CircularPair = (Scalar, Scalar);

fn combine_angles((sin_a, cos_a): &CircularPair, (sin_b, cos_b): &CircularPair) -> CircularPair {
    let mul = |a: &Scalar, b: &Scalar| Scalar::binary(BinOp::Mul, a.clone(), b.clone());
    (
        Scalar::binary(BinOp::Add, mul(sin_a, cos_b), mul(cos_a, sin_b)),
        Scalar::binary(BinOp::Sub, mul(cos_a, cos_b), mul(sin_a, sin_b)),
    )
}

fn normalize_circular(op: Elementary, angle: &Scalar) -> Option<Scalar> {
    let sin = Function::Elementary(Elementary::Sin);
    let cos = Function::Elementary(Elementary::Cos);
    let identity = || (Scalar::int(0), Scalar::int(1));
    let atom = |angle: &Scalar| {
        let angle = Ratio::of(angle)?.expression();
        if angle.number().is_some_and(Zero::is_zero) {
            return Some(identity());
        }
        Some((
            Scalar::call(sin.clone(), vec![angle.clone()]),
            Scalar::call(cos.clone(), vec![angle]),
        ))
    };
    let (sine, cosine) = if let Some(parts) = linear_parts(angle)
        && parts.iter().map(|(k, _)| k.unsigned_abs()).sum::<u32>() <= MAX_ANGLE_MULTIPLE as u32
    {
        let mut angles = Vec::new();
        for (k, part) in parts {
            if k == 0 {
                continue;
            }
            let (mut sine, cosine) = atom(&part)?;
            if k.is_negative() {
                sine = Scalar::binary(BinOp::Mul, Scalar::int(-1), sine);
            }
            angles.extend(std::iter::repeat_n(
                (sine, cosine),
                k.unsigned_abs() as usize,
            ));
        }
        if angles.is_empty() {
            identity()
        } else {
            let combine = |a, b| {
                let (s, c) = combine_angles(&a, &b);
                Some((Ratio::of(&s)?.expression(), Ratio::of(&c)?.expression()))
            };
            let mut angles = angles.into_iter();
            let first = angles.next()?;
            angles.try_fold(first, combine)?
        }
    } else {
        atom(angle)?
    };
    Some(match op {
        Elementary::Sin => sine,
        Elementary::Cos => cosine,
        Elementary::Tan => Scalar::binary(BinOp::Div, sine, cosine),
        _ => unreachable!("a circular function"),
    })
}

fn normalize_exp(value: &Scalar) -> Option<Scalar> {
    let atom = |value: Scalar| {
        if let Scalar::Call(Function::Ln, args) = &value
            && let [inner] = args.as_slice()
        {
            return inner.clone();
        }
        Scalar::call(Function::Exp, vec![value])
    };
    let Some(parts) = linear_parts(value) else {
        return Some(atom(value.clone()));
    };
    let factors = parts
        .into_iter()
        .map(|(k, term)| {
            let base = atom(Ratio::of(&term)?.expression());
            Some(if k == 1 {
                base
            } else {
                Scalar::binary(BinOp::Pow, base, Scalar::int(i128::from(k)))
            })
        })
        .collect::<Option<Vec<_>>>()?;
    Scalar::balanced(BinOp::Mul, factors)
}

fn normalize_log(value: &Scalar, bounds: &[BoundVariable], budget: &mut usize) -> Option<Scalar> {
    *budget = budget.checked_sub(1)?;
    match value {
        Scalar::Call(Function::Exp, args) if let [inner] = args.as_slice() => Some(inner.clone()),
        Scalar::Product(a, b) | Scalar::Quotient(a, b)
            if prove_scalar_sign(a, bounds, true) && prove_scalar_sign(b, bounds, true) =>
        {
            let op = if matches!(value, Scalar::Product(..)) {
                BinOp::Add
            } else {
                BinOp::Sub
            };
            Some(Scalar::binary(
                op,
                normalize_log(a, bounds, budget)?,
                normalize_log(b, bounds, budget)?,
            ))
        }
        Scalar::Power(u, k)
            if k.number()
                .and_then(integer)
                .is_some_and(|n| n.unsigned_abs() <= MAX_POWER)
                && prove_scalar_sign(u, bounds, true) =>
        {
            Some(Scalar::binary(
                BinOp::Mul,
                *k.clone(),
                normalize_log(u, bounds, budget)?,
            ))
        }
        _ => Some(Scalar::call(Function::Ln, vec![value.clone()])),
    }
}

// Reduce powers of sine or cosine using sin² + cos² = 1.
fn reduce_circular_squares(poly: &Poly, eliminate: Elementary) -> Option<Poly> {
    let keep = if eliminate == Elementary::Sin {
        Elementary::Cos
    } else {
        Elementary::Sin
    };
    if !poly.0.keys().any(|m| {
        m.iter().any(|(atom, power)| {
            *power >= 2
                && matches!(atom, Scalar::Call(Function::Elementary(op), _) if *op == eliminate)
        })
    }) {
        return None;
    }
    let mut result = Poly::default();
    for (monomial, coefficient) in &poly.0 {
        let mut reduced = monomial.clone();
        let mut substitutions = Vec::new();
        for (atom, power) in monomial {
            if *power >= 2
                && let Scalar::Call(Function::Elementary(f), args) = atom
                && *f == eliminate
            {
                if power % 2 == 0 {
                    reduced.remove(atom);
                } else {
                    reduced.insert(atom.clone(), 1);
                }
                let other = Poly::atom(Scalar::call(Function::Elementary(keep), args.clone()));
                let square = other.pow(2)?.scale(q_int(-1));
                substitutions.push(Poly::constant(q_one()).add(square)?.pow(power / 2)?);
            }
        }
        let mut term = Poly::term(reduced, coefficient.clone());
        for substitution in substitutions {
            term = term.mul(&substitution)?;
        }
        result = result.add(term)?;
    }
    Some(result)
}

// Squaring a product of radicals is valid only after checking its source domain.
fn guarded_even_power(a: Scalar, n: i32) -> Scalar {
    let mut root = false;
    a.visit(&mut |node| root |= matches!(node, Scalar::Call(Function::Sqrt, _)));
    if !root {
        return Scalar::binary(BinOp::Pow, a, Scalar::int(i128::from(n)));
    }
    match a {
        Scalar::Call(Function::Sqrt, mut xs) if xs.len() == 1 => {
            Scalar::binary(BinOp::Pow, xs.remove(0), Scalar::int(i128::from(n / 2)))
        }
        Scalar::Product(a, b) => Scalar::binary(
            BinOp::Mul,
            guarded_even_power(*a, n),
            guarded_even_power(*b, n),
        ),
        Scalar::Quotient(a, b) => Scalar::binary(
            BinOp::Div,
            guarded_even_power(*a, n),
            guarded_even_power(*b, n),
        ),
        a => Scalar::binary(BinOp::Pow, a, Scalar::int(i128::from(n))),
    }
}

fn prove_poly_sign(poly: &Poly, bounds: &[BoundVariable], strict: bool) -> bool {
    let positive = |q: &Q| q.is_positive() || (!strict && q.is_zero());
    if let Some(q) = poly.scalar() {
        return positive(&q);
    }
    let mut used = bounds.iter().filter(|bound| {
        poly.0.keys().any(|monomial| {
            monomial.keys().any(|atom| {
                let mut found = false;
                atom.visit_while(&mut |node| {
                    found |= matches!(node, Scalar::Variable(name) if *name == bound.symbol);
                    !found
                });
                found
            })
        })
    });
    if let (Some(bound), None) = (used.next(), used.next()) {
        if let Some(p) = poly.univariate(&bound.symbol) {
            return p.has_sign(&bound.range, strict);
        }
        if let Some(range) = bound.range.interval() {
            let scale = poly
                .0
                .values()
                .map(Signed::abs)
                .max()
                .expect("nonzero polynomial");
            return prove_box_sign(
                &poly.scale(scale.recip()).expression(),
                &bound.symbol,
                range,
                strict,
            );
        }
    }
    poly.0.iter().all(|(monomial, coefficient)| {
        positive(coefficient)
            && monomial.iter().all(|(atom, power)| {
                if !strict && power % 2 == 0 {
                    return true;
                }
                if let Scalar::Call(Function::Exp, args) = atom
                    && let [a] = args.as_slice()
                {
                    return defined_on(a, bounds);
                }
                matches!(atom, Scalar::Variable(name) if bounds.iter().any(|bound| {
                    bound.symbol == *name && bound.range.lo.as_ref().is_some_and(|lo| {
                        lo.is_positive() || (lo.is_zero() && (!strict || !bound.range.lo_closed))
                    })
                }))
            })
    })
}

pub(super) fn defined_on(value: &Scalar, bounds: &[BoundVariable]) -> bool {
    let strict_sign = |expr: &Scalar| {
        expr.interval(&BTreeMap::new())
            .is_some_and(|iv| !iv.contains_zero())
            || prove_scalar_sign(expr, bounds, true)
            || prove_scalar_sign(
                &Scalar::binary(BinOp::Mul, Scalar::int(-1), expr.clone()),
                bounds,
                true,
            )
    };
    match value {
        Scalar::Number(_) | Scalar::Variable(_) => true,
        Scalar::Sum(a, b) | Scalar::Difference(a, b) | Scalar::Product(a, b) => {
            defined_on(a, bounds) && defined_on(b, bounds)
        }
        Scalar::Quotient(a, b) => defined_on(a, bounds) && defined_on(b, bounds) && strict_sign(b),
        Scalar::Power(a, b) => {
            defined_on(a, bounds)
                && defined_on(b, bounds)
                && match b.exact() {
                    Some(power) if power.is_integer() && !power.is_negative() => true,
                    Some(power) if power.is_integer() => strict_sign(a),
                    _ => prove_scalar_sign(a, bounds, true),
                }
        }
        Scalar::Call(Function::Elementary(Elementary::Tan), args) => {
            matches!(args.as_slice(), [a] if defined_on(a, bounds) && strict_sign(&Scalar::call(
                Function::Elementary(Elementary::Cos), vec![a.clone()])))
        }
        Scalar::Call(Function::Sqrt, args) => {
            matches!(args.as_slice(), [a] if defined_on(a, bounds) && prove_scalar_sign(a, bounds, false))
        }
        Scalar::Call(Function::Ln | Function::Log10, args) => {
            matches!(args.as_slice(), [a] if defined_on(a, bounds) && prove_scalar_sign(a, bounds, true))
        }
        Scalar::Call(
            Function::Elementary(
                Elementary::Sin
                | Elementary::Cos
                | Elementary::Sinh
                | Elementary::Cosh
                | Elementary::Tanh
                | Elementary::Atan,
            )
            | Function::Abs
            | Function::Not
            | Function::Exp,
            args,
        ) => matches!(args.as_slice(), [a] if defined_on(a, bounds)),
        Scalar::Call(
            Function::Min | Function::Max | Function::Compare(_) | Function::And | Function::Or,
            args,
        ) => {
            matches!(args.as_slice(), [a, b] if defined_on(a, bounds) && defined_on(b, bounds))
        }
        Scalar::Call(Function::Mod, args) => {
            matches!(args.as_slice(), [a, b] if defined_on(a, bounds) && defined_on(b, bounds) && strict_sign(b))
        }
        Scalar::Call(Function::CheckDomain, args) => args.iter().all(|arg| defined_on(arg, bounds)),
        Scalar::Call(Function::Pi | Function::Parsec, args) => args.is_empty(),
        Scalar::Call(Function::Choice, args) if matches!(args.as_slice(), [g,a,b] if defined_on(g, bounds) && defined_on(a, bounds) && defined_on(b, bounds)) => {
            true
        }
        Scalar::Call(
            Function::Choice
            | Function::Elementary(_)
            | Function::Index
            | Function::Interp(_)
            | Function::Len
            | Function::Lookup(_)
            | Function::RowIndex(_)
            | Function::IntegerFold(..),
            _,
        )
        | Scalar::Integral { .. } => interval_on(value, bounds).is_some(),
        _ => false,
    }
}

fn interval_on(value: &Scalar, bounds: &[BoundVariable]) -> Option<Interval> {
    value.interval_with(&|name| bound_interval(bounds, name))
}

fn bound_interval(bounds: &[BoundVariable], name: &str) -> Option<Interval> {
    bounds
        .iter()
        .find(|bound| bound.symbol == name)?
        .range
        .interval()
}

fn prove_scalar_sign(value: &Scalar, bounds: &[BoundVariable], strict: bool) -> bool {
    if let Scalar::Call(Function::Exp, args) = value
        && let [u] = args.as_slice()
    {
        return defined_on(u, bounds);
    }
    if let Scalar::Product(a, b) | Scalar::Quotient(a, b) = value
        && prove_scalar_sign(a, bounds, true)
        && prove_scalar_sign(b, bounds, true)
    {
        return true;
    }
    if let Scalar::Power(base, exponent) = value
        && defined_on(exponent, bounds)
        && prove_scalar_sign(base, bounds, true)
    {
        return true;
    }
    let Some(ratio) = Ratio::of(value) else {
        return false;
    };
    let positive = |num: &Poly, den: &Poly| {
        prove_poly_sign(num, bounds, strict) && prove_poly_sign(den, bounds, true)
    };
    if positive(&ratio.num, &ratio.den)
        || positive(&ratio.num.scale(q_int(-1)), &ratio.den.scale(q_int(-1)))
    {
        return true;
    }
    for eliminate in [Elementary::Sin, Elementary::Cos] {
        let num = reduce_circular_squares(&ratio.num, eliminate);
        let den = reduce_circular_squares(&ratio.den, eliminate);
        if (num.is_some() || den.is_some())
            && positive(
                num.as_ref().unwrap_or(&ratio.num),
                den.as_ref().unwrap_or(&ratio.den),
            )
        {
            return true;
        }
    }
    interval_on(value, bounds).is_some_and(|iv| iv.lo.is_positive() || (!strict && iv.lo.is_zero()))
}

fn prove_box_sign(value: &Scalar, symbol: &str, range: Interval, strict: bool) -> bool {
    let positive = |iv: &Interval| iv.lo.is_positive() || (!strict && iv.lo.is_zero());
    let mut pending = vec![(range, 0)];
    let mut remaining = 2048;
    while let Some((panel, depth)) = pending.pop() {
        if remaining == 0 {
            return false;
        }
        remaining -= 1;
        let vars = BTreeMap::from([(symbol.to_string(), panel.clone())]);
        if value.interval(&vars).as_ref().is_some_and(positive) {
            continue;
        }
        if depth == 18 || panel.is_point() {
            return false;
        }
        let mid = (&panel.lo + &panel.hi) / q_int(2);
        let mid_vars = BTreeMap::from([(symbol.to_string(), Interval::point(mid.clone()))]);
        if value
            .interval(&mid_vars)
            .is_some_and(|iv| iv.hi.is_negative())
        {
            return false;
        }
        let jets = BTreeMap::from([(symbol.to_string(), Jet6::var(panel.clone()))]);
        if let Some(jet) = value.jet(&jets)
            && (taylor_sign(value, symbol, &panel, &jet, false, strict)
                || taylor_sign(value, symbol, &panel, &jet, true, strict))
        {
            continue;
        }
        pending.push((Interval::new(mid.clone(), panel.hi), depth + 1));
        pending.push((Interval::new(panel.lo, mid), depth + 1));
    }
    true
}

fn taylor_sign(
    value: &Scalar,
    symbol: &str,
    panel: &Interval,
    derivative: &Jet6,
    reverse: bool,
    strict: bool,
) -> bool {
    let endpoint = if reverse { &panel.hi } else { &panel.lo };
    let vars = BTreeMap::from([(
        symbol.to_string(),
        Jet6::var(Interval::point(endpoint.clone())),
    )]);
    let Some(at) = value.jet(&vars) else {
        return false;
    };
    let step = Interval::new(q_zero(), panel.width());
    // The Taylor remainder uses the derivative enclosure over the entire panel.
    let mut coefficients = at.c;
    coefficients[6] = derivative.c[6].clone();
    let first = if strict {
        0
    } else {
        coefficients
            .iter()
            .position(|c| !(c.is_point() && c.lo.is_zero()))
            .unwrap_or(6)
    };
    let mut residual = coefficients[6].clone();
    for i in (first..6).rev() {
        let coefficient = if reverse && i % 2 == 1 {
            coefficients[i].neg()
        } else {
            coefficients[i].clone()
        };
        residual = coefficient.add(&step.mul(&residual));
    }
    residual.lo.is_positive() || (!strict && residual.lo.is_zero())
}

impl Checker<'_> {
    pub(super) fn scaling(&self, expand: &Expand<'_>) -> Option<Disposition> {
        let Goal::Prop(prop) = &self.claim.goal else {
            return None;
        };
        let mut prop = prop;
        let mut scope = Scope {
            parameters: expand.parameter_bindings.clone(),
            ..Scope::default()
        };
        let mut scales = Vec::new();
        while let Prop::Forall { var, domain, body } = prop {
            let range = Range::from_domain(expand, &scope, domain)?;
            if range.is_empty() {
                return Some(blocked(
                    RefusalReason::DomainViolation,
                    "scaling domain is empty",
                ));
            }
            let symbol = format!("@scale:{}", scales.len());
            scope
                .locals
                .insert(var.text.clone(), Scalar::Variable(symbol.clone()));
            scales.push(BoundVariable {
                kind: QuantifierKind::Forall,
                name: var.text.clone(),
                symbol,
                range,
            });
            prop = body;
        }
        let Prop::Invariant {
            target,
            vars,
            images,
        } = prop
        else {
            return None;
        };
        if vars.len() != images.len() {
            return None;
        }
        let target_name = target.dotted();
        let theory_name = self
            .program
            .bridges
            .get(&target_name)
            .map_or(target_name.as_str(), |bridge| bridge.theory.as_str());
        let parameters = self
            .program
            .theories
            .get(theory_name)
            .map(|theory| &theory.params)
            .or_else(|| {
                self.program
                    .defs
                    .get(&target_name)
                    .map(|def| &def.def.params)
            })?;
        let mut original = Symbols::new();
        for param in parameters {
            let name = &param.name.text;
            let value = if vars.iter().any(|var| var.text == *name) {
                Scalar::Variable(name.clone())
            } else {
                expand
                    .bindings
                    .get(name)
                    .cloned()
                    .unwrap_or_else(|| Scalar::Variable(name.clone()))
            };
            original.insert(name.clone(), value);
        }
        scope.locals.extend(original.clone());
        let mut transformed = original.clone();
        let mut identities = true;
        for (var, image) in vars.iter().zip(images) {
            let image = expand.scalar(image, &scope)?;
            if let Some(disposition) = scaling_table_issue(&image, &scales) {
                return Some(disposition);
            }
            match scaling_domain(&image, &scales, None) {
                Certificate::Fails => return Some(singular_scaling()),
                Certificate::Unknown => identities = false,
                Certificate::Holds => {}
            }
            transformed.insert(var.text.clone(), image);
        }
        let scaled: BTreeSet<String> = vars
            .iter()
            .map(|var| var.text.clone())
            .chain(scales.iter().map(|scale| scale.symbol.clone()))
            .collect();
        let collect = |parameters| scaling_outputs(expand, target, parameters);
        let outputs = collect(original)?;
        let changed = collect(transformed)?;
        if outputs.is_empty() {
            return None;
        }
        for ((label, before), (_, after)) in outputs.iter().zip(&changed) {
            if let Some(disposition) =
                scaling_table_issue(before, &scales).or_else(|| scaling_table_issue(after, &scales))
            {
                return Some(disposition);
            }
            let domain = scaling_domain(after, &scales, Some(before));
            if domain == Certificate::Fails {
                return Some(singular_scaling());
            }
            let identical = Ratio::difference(
                &log_normal_form(before, &scales),
                &log_normal_form(after, &scales),
            )
            .is_some_and(|difference| difference.num.is_zero());
            let mut probes_passed = 0;
            for seed in [2, 3] {
                let mut assigned = BTreeMap::new();
                for BoundVariable { symbol, range, .. } in &scales {
                    let preferred = q_int(seed);
                    let point = if range.contains(&preferred) {
                        preferred
                    } else {
                        range.probes().into_iter().next()?
                    };
                    assigned.insert(symbol.clone(), point);
                }
                let mut probe = ScalingProbe {
                    values: assigned,
                    functions: BTreeMap::new(),
                    seed,
                    scaled: &scaled,
                    atoms: BTreeMap::new(),
                    bound: Vec::new(),
                };
                if let (Some(a), Some(b)) = (probe.apply(before), probe.apply(after)) {
                    if let (Some(a), Some(b)) = (a.exact(), b.exact()) {
                        if a != b {
                            return Some(conflict(
                                EXACT,
                                format!(
                                    "{label} changes from {} to {} at probe {seed}",
                                    q_canonical(&a),
                                    q_canonical(&b)
                                ),
                            ));
                        }
                        probes_passed += 1;
                    } else if let Some(factor) = probe_factor(&a, &b)
                        && interval_comparison(&factor, CmpOp::Eq, &Interval::from_int(1))
                            == Certificate::Fails
                    {
                        return Some(conflict(
                            EXACT,
                            format!(
                                "{label} changes by a factor {} at probe {seed}",
                                format_box(&factor)
                            ),
                        ));
                    } else if let (Some(a), Some(b)) =
                        (a.interval(&BTreeMap::new()), b.interval(&BTreeMap::new()))
                    {
                        if interval_comparison(&a, CmpOp::Eq, &b) == Certificate::Fails {
                            return Some(conflict(
                                EXACT,
                                format!(
                                    "{label} changes from {} to {} at probe {seed}",
                                    format_box(&a),
                                    format_box(&b)
                                ),
                            ));
                        }
                        if identical {
                            probes_passed += 1;
                        }
                    }
                }
            }
            identities &= domain == Certificate::Holds && identical && probes_passed == 2;
        }
        identities.then(|| conditional("every output is invariant under the declared scaling"))
    }
}

fn scaling_table_issue(value: &Scalar, scales: &[BoundVariable]) -> Option<Disposition> {
    let mut result = None;
    value.visit_while(&mut |node| {
        if matches!(result, Some(Disposition::Blocked { .. })) {
            return false;
        }
        // Respect evaluation order under binders and conditional selection.
        let partial = matches!(
            node,
            Scalar::Call(
                Function::Lookup(_)
                    | Function::RowIndex(_)
                    | Function::IntegerFold(..)
                    | Function::TableError(_)
                    | Function::Choice
                    | Function::Let(_)
                    | Function::Root(_),
                _
            ) | Scalar::Integral { .. }
        );
        if !partial {
            return true;
        }
        if node.has_table_operation() {
            let tables = TableEvaluation::default();
            let value = node.interval_checked(&|name| bound_interval(scales, name), &tables);
            match tables.finish(value) {
                Err(error) => result = Some(table_disposition(error)),
                Ok(None) if result.is_none() => {
                    result = Some(unresolved(
                        UnresolvedReason::BoundTooLoose,
                        "cannot certify table access over the scaling domain",
                    ));
                }
                _ => {}
            }
        }
        false
    });
    result
}

fn singular_scaling() -> Disposition {
    blocked(
        RefusalReason::DomainViolation,
        "the scaling transformation violates a required function domain",
    )
}

fn log_factors(
    argument: &Scalar,
    scales: &[BoundVariable],
) -> Option<(Scalar, Vec<(Scalar, i64)>)> {
    let mut ratio = Ratio::of(argument)?;
    let num = ratio.num.common_factor();
    let den = ratio.den.common_factor();
    let mut terms = Vec::new();
    for scale in scales {
        let atom = Scalar::Variable(scale.symbol.clone());
        let n = num.get(&atom).copied().unwrap_or(0);
        let d = den.get(&atom).copied().unwrap_or(0);
        if n == d || !prove_poly_sign(&Poly::atom(atom.clone()), scales, true) {
            continue;
        }
        if n > 0 {
            ratio.num = ratio
                .num
                .divide_monomial(&Monomial::from([(atom.clone(), n)]));
        }
        if d > 0 {
            ratio.den = ratio
                .den
                .divide_monomial(&Monomial::from([(atom.clone(), d)]));
        }
        terms.push((atom, i64::from(n) - i64::from(d)));
    }
    Some((ratio.expression(), terms))
}

fn log_normal_form(expr: &Scalar, scales: &[BoundVariable]) -> Scalar {
    rewrite(expr, &|term| {
        let Scalar::Call(f @ (Function::Ln | Function::Log10), args) = term else {
            return None;
        };
        let [argument] = args.as_slice() else {
            return None;
        };
        let (rest, terms) = log_factors(&log_normal_form(argument, scales), scales)?;
        let log = |x| Scalar::call(f.clone(), vec![x]);
        Some(terms.into_iter().fold(log(rest), |sum, (atom, k)| {
            Scalar::binary(
                BinOp::Add,
                sum,
                Scalar::binary(BinOp::Mul, Scalar::int(k.into()), log(atom)),
            )
        }))
    })
}

fn scaling_domain(
    value: &Scalar,
    scales: &[BoundVariable],
    original: Option<&Scalar>,
) -> Certificate {
    let image = original.is_none();
    let mut positive_arguments = BTreeSet::new();
    if let Some(original) = original {
        original.visit_while(&mut |expr| {
            if let Scalar::Call(Function::Ln | Function::Log10, args) = expr
                && let [arg] = args.as_slice()
                && let Some(r) = Ratio::of(arg)
            {
                positive_arguments.insert(r.expression());
            }
            !matches!(
                expr,
                Scalar::Call(Function::Choice, _) | Scalar::Integral { .. }
            )
        });
    }
    let depends = |value: &Scalar| {
        let mut dependent = false;
        value.visit(&mut |expr| {
            if let Scalar::Variable(name) = expr {
                dependent |= scales.iter().any(|scale| scale.symbol == *name);
            }
        });
        dependent
    };
    let negative = |value: &Scalar| {
        prove_scalar_sign(
            &Scalar::binary(BinOp::Mul, Scalar::int(-1), value.clone()),
            scales,
            true,
        )
    };
    let nonzero = |poly: &Poly| {
        prove_poly_sign(poly, scales, true) || prove_poly_sign(&poly.scale(q_int(-1)), scales, true)
    };
    let mut result = Certificate::Holds;
    value.visit_while(&mut |expr| {
        if result == Certificate::Fails {
            return false;
        }
        if let Scalar::Call(Function::Invalid(failure), _) = expr {
            result = match failure {
                Failure::Domain(_) => Certificate::Fails,
                Failure::Unresolved(_) => Certificate::Unknown,
            };
            return false;
        }
        if let Scalar::Call(Function::Ln | Function::Log10, args) = expr
            && let [arg] = args.as_slice()
        {
            if image
                && prove_scalar_sign(
                    &Scalar::binary(BinOp::Mul, Scalar::int(-1), arg.clone()),
                    scales,
                    false,
                )
            {
                result = Certificate::Fails;
                return false;
            }
            if !image
                && depends(arg)
                && log_factors(arg, scales).is_some_and(|(rest, _)| {
                    !depends(&rest)
                        && (positive_arguments.contains(&rest)
                            || prove_scalar_sign(&rest, scales, true))
                })
            {
                return true;
            }
        }
        if let Scalar::Call(f, _) = expr
            && matches!(
                f,
                Function::Choice
                    | Function::Elementary(Elementary::Tan | Elementary::Asin | Elementary::Acos)
                    | Function::Ln
                    | Function::Log10
                    | Function::Sqrt
            )
        {
            if (image || depends(expr)) && !defined_on(expr, scales) {
                result = Certificate::Unknown;
            }
            if *f == Function::Choice {
                return false;
            }
        }
        let den = match expr {
            Scalar::Quotient(_, den) => den,
            Scalar::Power(base, exponent) => {
                let power = exponent.exact().or_else(|| {
                    let range = interval_on(exponent, scales)?;
                    range.is_point().then_some(range.lo)
                });
                match power {
                    Some(power) => {
                        if (power.denom() % 2u8).is_zero() {
                            if negative(base) {
                                result = Certificate::Fails;
                                return false;
                            }
                            if (image || depends(expr)) && !prove_scalar_sign(base, scales, false) {
                                result = Certificate::Unknown;
                            }
                        }
                        if !power.is_negative() {
                            return true;
                        }
                    }
                    None => {
                        if !prove_scalar_sign(base, scales, true) {
                            result = Certificate::Unknown;
                        }
                        if !negative(exponent) {
                            return true;
                        }
                    }
                }
                base
            }
            _ => return true,
        };
        let ratio = Ratio::of(den);
        if ratio.as_ref().is_some_and(|r| r.num.is_zero())
            || interval_on(den, scales).is_some_and(|iv| iv.is_zero())
            || scales
                .iter()
                .filter(|scale| scale.range.contains(&q_zero()))
                .any(|scale| {
                    let at_zero = rewrite(den, &|term| {
                        matches!(term, Scalar::Variable(name) if *name == scale.symbol)
                            .then(|| Scalar::int(0))
                    });
                    Ratio::of(&at_zero).is_some_and(|ratio| ratio.num.is_zero())
                        || at_zero
                            .interval(&BTreeMap::new())
                            .is_some_and(|iv| iv.is_zero())
                })
        {
            result = Certificate::Fails;
            return false;
        }
        if image {
            if !prove_scalar_sign(den, scales, true) && !negative(den) {
                result = Certificate::Unknown;
            }
            return true;
        }
        if !depends(den) {
            return true;
        }
        let Some(ratio) = ratio else {
            result = Certificate::Unknown;
            return false;
        };
        // Scale-independent factors retain the original output's domain requirements.
        let common = ratio.num.common_factor();
        let rest = ratio.num.divide_monomial(&common);
        if common
            .into_keys()
            .any(|atom| depends(&atom) && !nonzero(&Poly::atom(atom)))
            || (rest.0.keys().any(|term| term.keys().any(depends)) && !nonzero(&rest))
        {
            result = Certificate::Unknown;
        }
        true
    });
    result
}

pub(super) fn scaling_outputs<'a>(
    expand: &Expand<'a>,
    target: &Path,
    parameters: Symbols,
) -> Option<Vec<(String, Scalar)>> {
    let target = target.dotted();
    let binders = |names: Vec<&str>| -> Symbols {
        names
            .into_iter()
            .map(|name| {
                (
                    name.into(),
                    parameters
                        .get(name)
                        .cloned()
                        .unwrap_or_else(|| Scalar::Variable(name.into())),
                )
            })
            .collect()
    };
    let definition = |def: &'a Def, scope: &Scope<'a>| {
        expand.definition_guard(def, scope, 128)?;
        expand.scalar(&def.body, scope)
    };
    if let Some(bridge) = expand.program.bridges.get(&target) {
        let theory = expand.program.theories.get(&bridge.theory)?;
        return bridge
            .arms
            .iter()
            .map(|arm| {
                let locals = binders(arm.binders.iter().map(|b| b.text.as_str()).collect());
                let scope = Scope {
                    locals,
                    theory: Some(theory),
                    parameters: Some(Theory {
                        decl: theory,
                        params: Rc::new(parameters.clone()),
                    }),
                    bridge: Some(bridge),
                    ..Scope::default()
                };
                Some((arm.label.dotted(), expand.scalar(&arm.body, &scope)?))
            })
            .collect();
    }
    if let Some(theory) = expand.program.theories.get(&target) {
        return theory
            .defs
            .iter()
            .map(|(name, def)| {
                let scope = Scope {
                    locals: binders(param_names(&def.params)),
                    theory: Some(theory),
                    parameters: Some(Theory {
                        decl: theory,
                        params: Rc::new(parameters.clone()),
                    }),
                    ..Scope::default()
                };
                Some((name.clone(), definition(def, &scope)?))
            })
            .collect();
    }
    let def = &expand.program.defs.get(&target)?.def;
    let scope = Scope {
        locals: binders(param_names(&def.params)),
        ..Scope::default()
    };
    Some(vec![(target, definition(def, &scope)?)])
}

struct ScalingProbe<'s> {
    values: BTreeMap<String, Q>,
    functions: BTreeMap<Function, BTreeMap<Vec<Scalar>, FunctionProbe>>,
    seed: i128,
    scaled: &'s BTreeSet<String>,
    /// Integrals that read no scaled symbol are untouched by the scaling and probe as shared atoms.
    atoms: BTreeMap<Scalar, Q>,
    bound: Vec<String>,
}

struct FunctionProbe {
    arguments: Vec<Interval>,
    value: Q,
}

impl ScalingProbe<'_> {
    fn reads_scaled(&self, value: &Scalar) -> bool {
        let mut reads = false;
        value.visit(&mut |expr| {
            if let Scalar::Variable(name) = expr {
                reads |= self.scaled.contains(name);
            }
        });
        reads
    }

    fn integral(&mut self, value: &Scalar) -> Option<Scalar> {
        let Scalar::Integral {
            variable,
            lo,
            hi,
            body,
        } = value
        else {
            return None;
        };
        if !self.reads_scaled(value) {
            let next = q_rat(2 * self.seed + 1 + 2 * self.atoms.len() as i128, 3);
            return Some(Scalar::Number(
                self.atoms.entry(value.clone()).or_insert(next).clone(),
            ));
        }
        let lo = self.apply(lo)?;
        let hi = self.apply(hi)?;
        self.bound.push(variable.clone());
        let body = self.apply(body);
        self.bound.pop();
        let body = body?;
        // Interval arithmetic rounds on an absolute grid, so SI-sized coefficients are brought to unit size.
        let (scale, body) = unit_sized(&body).unwrap_or_else(|| (q_one(), body));
        let integral = Scalar::Integral {
            variable: variable.clone(),
            lo: Box::new(lo),
            hi: Box::new(hi),
            body: Box::new(body),
        };
        Some(Scalar::binary(BinOp::Mul, Scalar::Number(scale), integral))
    }

    fn opaque(&mut self, function: &Function, args: &[Scalar]) -> Option<Scalar> {
        let args_enclosed = args
            .iter()
            .map(|arg| arg.interval(&BTreeMap::new()))
            .collect::<Option<Vec<_>>>()?;
        let normalized = args
            .iter()
            .zip(&args_enclosed)
            .map(|(arg, enclosure)| {
                if enclosure.is_point() {
                    Some(Scalar::Number(enclosure.lo.clone()))
                } else {
                    Some(Ratio::of(arg)?.expression())
                }
            })
            .collect::<Option<Vec<_>>>()?;
        let points = self.functions.entry(function.clone()).or_default();
        if let Some(point) = points.get(&normalized) {
            return Some(Scalar::Number(point.value.clone()));
        }
        if points.len() >= 64 {
            return None;
        }
        for (earlier, point) in points.iter() {
            if earlier.len() != normalized.len()
                || args_enclosed
                    .iter()
                    .zip(&point.arguments)
                    .any(|(a, b)| interval_comparison(a, CmpOp::Eq, b) == Certificate::Fails)
            {
                continue;
            }
            // Distinct expressions can denote the same argument.
            return earlier
                .iter()
                .zip(&normalized)
                .all(|(a, b)| prove_pair(a, CmpOp::Eq, b, &[]).is_some())
                .then(|| Scalar::Number(point.value.clone()));
        }
        let value = q_int(self.seed + points.len() as i128);
        points.insert(
            normalized,
            FunctionProbe {
                arguments: args_enclosed,
                value: value.clone(),
            },
        );
        Some(Scalar::Number(value))
    }

    fn apply(&mut self, value: &Scalar) -> Option<Scalar> {
        let binary =
            |probe: &mut Self, op, a, b| Some(Scalar::binary(op, probe.apply(a)?, probe.apply(b)?));
        match value {
            Scalar::Number(_) => Some(value.clone()),
            Scalar::Variable(name) if self.bound.contains(name) => Some(value.clone()),
            Scalar::Variable(name) => {
                let value = q_rat(self.seed + self.values.len() as i128, 64);
                Some(Scalar::Number(
                    self.values.entry(name.clone()).or_insert(value).clone(),
                ))
            }
            Scalar::Sum(a, b) => binary(self, BinOp::Add, a, b),
            Scalar::Difference(a, b) => binary(self, BinOp::Sub, a, b),
            Scalar::Product(a, b) => binary(self, BinOp::Mul, a, b),
            Scalar::Quotient(a, b) => binary(self, BinOp::Div, a, b),
            Scalar::Power(a, b) => binary(self, BinOp::Pow, a, b),
            Scalar::Call(Function::Root(_), _) => None,
            Scalar::Call(f, args) => {
                let args = args
                    .iter()
                    .map(|arg| self.apply(arg))
                    .collect::<Option<Vec<_>>>()?;
                if matches!(f, Function::Opaque(_) | Function::Parameter(..)) {
                    return self.opaque(f, &args);
                }
                Some(Scalar::call(f.clone(), args))
            }
            Scalar::Integral { .. } => self.integral(value),
            Scalar::Unsupported => None,
        }
    }
}

// SI-scaled probe values sit below the absolute interval grid, so outputs are compared by their ratio.
fn probe_factor(before: &Scalar, after: &Scalar) -> Option<Interval> {
    // The quotient normalization may cancel singular factors. Both source outputs
    // must exist at this probe before their normalized ratio can be a witness.
    if !defined_on(before, &[]) || !defined_on(after, &[]) {
        return None;
    }
    let (scale, ratio) = unit_sized(&Scalar::binary(BinOp::Div, before.clone(), after.clone()))?;
    Some(
        ratio
            .interval(&BTreeMap::new())?
            .mul(&Interval::point(scale)),
    )
}

fn unit_sized(value: &Scalar) -> Option<(Q, Scalar)> {
    let ratio = Ratio::of(value)?;
    let magnitude = |poly: &Poly| {
        let largest = poly.0.values().map(Signed::abs).max()?;
        let bits = largest.numer().bits() as i64 - largest.denom().bits() as i64;
        q_pow_i32(&q_int(2), i32::try_from(bits).ok()?)
    };
    let (num, den) = (magnitude(&ratio.num)?, magnitude(&ratio.den)?);
    let normalized = Ratio {
        num: ratio.num.scale(num.recip()),
        den: ratio.den.scale(den.recip()),
    };
    Some((num / den, normalized.expression()))
}

#[derive(Clone)]
pub(super) struct Polynomial(pub(super) Vec<Q>);

impl Polynomial {
    fn new(mut coefficients: Vec<Q>) -> Self {
        while coefficients.last().is_some_and(Zero::is_zero) {
            coefficients.pop();
        }
        Self(coefficients)
    }

    fn zero() -> Self {
        Self(Vec::new())
    }

    fn is_zero(&self) -> bool {
        self.0.is_empty()
    }

    fn constant(value: Q) -> Self {
        Self::new(vec![value])
    }

    fn eval(&self, x: &Q) -> Q {
        self.0
            .iter()
            .rev()
            .fold(q_zero(), |sum, coefficient| sum * x + coefficient)
    }

    fn derivative(&self) -> Self {
        Self(
            self.0
                .iter()
                .enumerate()
                .skip(1)
                .map(|(i, coefficient)| coefficient * q_int(i as i128))
                .collect(),
        )
    }

    fn add(&self, other: &Self) -> Self {
        let mut terms = self.0.clone();
        terms.resize(terms.len().max(other.0.len()), q_zero());
        for (coefficient, addend) in terms.iter_mut().zip(&other.0) {
            *coefficient += addend;
        }
        Self::new(terms)
    }

    fn scale(&self, factor: &Q) -> Self {
        if factor.is_zero() {
            return Self::zero();
        }
        Self(self.0.iter().map(|c| c * factor).collect())
    }

    fn sub(&self, other: &Self) -> Self {
        self.add(&other.scale(&q_int(-1)))
    }

    fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        let mut terms = vec![q_zero(); self.0.len() + other.0.len() - 1];
        for (i, a) in self.0.iter().enumerate() {
            for (j, b) in other.0.iter().enumerate() {
                terms[i + j] += a * b;
            }
        }
        Self(terms)
    }

    fn div_rem(&self, other: &Self) -> Option<(Self, Self)> {
        let leading = other.0.last()?;
        let degree = other.0.len() - 1;
        if self.0.len() <= degree {
            return Some((Self::zero(), self.clone()));
        }
        let mut remainder = self.0.clone();
        let mut quotient = vec![q_zero(); self.0.len() - degree];
        for (i, coefficient) in quotient.iter_mut().enumerate().rev() {
            *coefficient = &remainder[i + degree] / leading;
            for (j, divisor) in other.0.iter().enumerate() {
                remainder[i + j] -= &*coefficient * divisor;
            }
        }
        Some((Self::new(quotient), Self::new(remainder)))
    }

    fn divide(&self, other: &Self) -> Option<Self> {
        let (quo, rem) = self.div_rem(other)?;
        rem.is_zero().then_some(quo)
    }

    fn gcd(&self, other: &Self) -> Self {
        let mut a = self.clone();
        let mut b = other.clone();
        while !b.is_zero() {
            let (_, r) = a.div_rem(&b).expect("nonzero divisor");
            a = b;
            b = r;
        }
        a.0.last()
            .map_or_else(Self::zero, |leading| a.scale(&leading.recip()))
    }

    fn side_is_positive(&self, x: &Q, from_right: bool) -> Option<bool> {
        let mut derivative = self.clone();
        let mut odd = false;
        while !derivative.is_zero() {
            let value = derivative.eval(x);
            if !value.is_zero() {
                return Some(value.is_positive() ^ (!from_right && odd));
            }
            derivative = derivative.derivative();
            odd = !odd;
        }
        None
    }

    fn sturm(&self) -> Sturm {
        let mut sequence = Vec::new();
        if !self.is_zero() {
            let square_free = self
                .divide(&self.gcd(&self.derivative()))
                .expect("exact gcd");
            let mut a = square_free;
            let mut b = a.derivative();
            sequence.push(a.clone());
            while !b.is_zero() {
                let (_, r) = a.div_rem(&b).expect("nonzero Sturm divisor");
                sequence.push(b.clone());
                a = b;
                b =
                    r.0.last()
                        .map_or_else(Self::zero, |leading| r.scale(&(-leading.abs().recip())));
            }
        }
        Sturm(sequence)
    }

    fn odd_part(&self) -> Option<Self> {
        let mut repeated = self.gcd(&self.derivative());
        let mut simple = self.divide(&repeated)?;
        let mut result = Self::constant(q_one());
        let mut odd = true;
        while simple.0.len() > 1 {
            let gcd = simple.gcd(&repeated);
            if odd {
                result = result.mul(&simple.divide(&gcd)?);
            }
            simple = gcd;
            repeated = repeated.divide(&simple)?;
            odd = !odd;
        }
        Some(result)
    }

    fn nonnegative(&self, lo: &Q, hi: &Q) -> bool {
        if lo == hi {
            return !self.eval(lo).is_negative();
        }
        if self.is_zero() {
            return true;
        }
        // A real root changes the sign exactly when its multiplicity is odd.
        self.side_is_positive(lo, true) == Some(true)
            && self
                .odd_part()
                .is_some_and(|p| p.sturm().count(lo, hi) == 0)
    }

    fn inf_is_positive(&self, positive_inf: bool) -> Option<bool> {
        let leading = self.0.last()?;
        let odd = (self.0.len() - 1) % 2 == 1;
        Some(leading.is_positive() ^ (!positive_inf && odd))
    }

    fn has_sign(&self, range: &Range, strict: bool) -> bool {
        if self.is_zero() {
            return !strict;
        }
        if let (Some(lo), Some(hi)) = (&range.lo, &range.hi)
            && lo == hi
        {
            let at = self.eval(lo);
            return at.is_positive() || (!strict && at.is_zero());
        }
        let first_sign = range.lo.as_ref().map_or_else(
            || self.inf_is_positive(false),
            |lo| self.side_is_positive(lo, true),
        );
        if first_sign != Some(true) {
            return false;
        }
        let all_roots;
        let odd_roots;
        let sturm = if strict {
            if (range.lo_closed && range.lo.as_ref().is_some_and(|lo| self.eval(lo).is_zero()))
                || (range.hi_closed && range.hi.as_ref().is_some_and(|hi| self.eval(hi).is_zero()))
            {
                return false;
            }
            all_roots = self.sturm();
            &all_roots
        } else {
            let Some(odd) = self.odd_part() else {
                return false;
            };
            odd_roots = odd.sturm();
            &odd_roots
        };
        sturm.count_open(range.lo.as_ref(), range.hi.as_ref()) == 0
    }

    fn rational_roots(&self, lo: &Q, hi: &Q) -> Option<BTreeSet<Q>> {
        let mut roots = BTreeSet::new();
        match self.0.as_slice() {
            [] | [_] => {}
            [a, b] => {
                roots.insert(-a / b);
            }
            [a, b, c] => {
                if let Some(sqrt) = exact_sqrt(&(b * b - q_int(4) * a * c)) {
                    roots.insert((-b - &sqrt) / (q_int(2) * c));
                    roots.insert((-b + sqrt) / (q_int(2) * c));
                }
            }
            terms => {
                let mut denominator = num_bigint::BigInt::one();
                for term in terms {
                    let mut a = denominator.clone();
                    let mut b = term.denom().clone();
                    while !b.is_zero() {
                        let remainder = a % &b;
                        a = b;
                        b = remainder;
                    }
                    denominator = denominator / a * term.denom();
                }
                let leading = terms.last()? * denominator;
                let limit = q_one() / (q_int(2) * &leading * leading.abs()).abs();
                let sturm = self.sturm();
                let mut pending = vec![(lo.clone(), hi.clone(), sturm.count(lo, hi), 0)];
                while let Some((lo, hi, count, depth)) = pending.pop() {
                    if count == 0 {
                        continue;
                    }
                    let mid = (&lo + &hi) / q_int(2);
                    if count == 1 && &hi - &lo < limit {
                        if let Some(root) = self.root_convergent(&mid, &lo, &hi) {
                            roots.insert(root);
                        }
                        continue;
                    }
                    if depth >= 512 {
                        return None;
                    }
                    if self.eval(&mid).is_zero() {
                        roots.insert(mid.clone());
                    }
                    let left_count = sturm.count(&lo, &mid);
                    let right_count = sturm.count(&mid, &hi);
                    pending.push((mid.clone(), hi, right_count, depth + 1));
                    pending.push((lo, mid, left_count, depth + 1));
                }
            }
        }
        roots.retain(|root| lo < root && root < hi);
        Some(roots)
    }

    fn root_convergent(&self, midpoint: &Q, lo: &Q, hi: &Q) -> Option<Q> {
        use num_bigint::BigInt;
        // Below the rational-root denominator bound, any rational root is a convergent.
        let mut remaining = midpoint.clone();
        let (mut p_prev, mut p) = (BigInt::zero(), BigInt::one());
        let (mut q_prev, mut q) = (BigInt::one(), BigInt::zero());
        loop {
            let term = remaining.floor().to_integer();
            (p_prev, p) = (p.clone(), &term * p + p_prev);
            (q_prev, q) = (q.clone(), &term * q + q_prev);
            let root = Q::new(p.clone(), q.clone());
            if lo < &root && &root < hi && self.eval(&root).is_zero() {
                return Some(root);
            }
            let fraction = remaining - term;
            if fraction.is_zero() {
                return None;
            }
            remaining = fraction.recip();
        }
    }
}

struct Sturm(Vec<Polynomial>);

impl Sturm {
    fn variations(&self, x: Option<&Q>, from_right: bool) -> usize {
        let mut previous = None;
        let mut changes = 0;
        for sign in self.0.iter().filter_map(|p| match x {
            Some(point) => p.side_is_positive(point, from_right),
            None => p.inf_is_positive(!from_right),
        }) {
            if previous.is_some_and(|p| p != sign) {
                changes += 1;
            }
            previous = Some(sign);
        }
        changes
    }

    fn count_open(&self, lo: Option<&Q>, hi: Option<&Q>) -> usize {
        if lo.zip(hi).is_some_and(|(lo, hi)| lo >= hi) {
            return 0;
        }
        self.variations(lo, true) - self.variations(hi, false)
    }

    fn count(&self, lo: &Q, hi: &Q) -> usize {
        self.count_open(Some(lo), Some(hi))
    }
}

fn nonnegative_when_negative(poly: &Polynomial, filter: &Polynomial, lo: &Q, hi: &Q) -> bool {
    if poly.nonnegative(lo, hi) || filter.nonnegative(lo, hi) {
        return true;
    }
    let sturm = poly.mul(filter).sturm();
    let mut pending = vec![(lo.clone(), hi.clone(), 0)];
    while let Some((lo, hi, depth)) = pending.pop() {
        let negative_near = |x: &Q, right| {
            poly.side_is_positive(x, right) == Some(false)
                && filter.side_is_positive(x, right) == Some(false)
        };
        if negative_near(&lo, true)
            || negative_near(&hi, false)
            || (lo == hi && poly.eval(&lo).is_negative() && filter.eval(&lo).is_negative())
        {
            return false;
        }
        if sturm.count(&lo, &hi) <= 1 {
            continue;
        }
        if depth >= 512 {
            return false;
        }
        let mid = (&lo + &hi) / q_int(2);
        pending.push((mid.clone(), hi, depth + 1));
        pending.push((lo, mid, depth + 1));
    }
    true
}

pub(super) fn sos_claim(problems: &[Problem], measures: &mut Measures) -> Option<Disposition> {
    let [problem] = problems else { return None };
    let first = &problem.comparison.first;
    let (value, bound, strict) = match problem.comparison.links.as_slice() {
        [(op @ (CmpOp::Ge | CmpOp::Gt), rhs)] => (first, rhs, *op == CmpOp::Gt),
        [(op @ (CmpOp::Le | CmpOp::Lt), rhs)] => (rhs, first, *op == CmpOp::Lt),
        _ => return None,
    };
    let bounds = &problem.bounds;
    if !defined_on(value, bounds) || !defined_on(bound, bounds) {
        return None;
    }
    let threshold = bound.exact();
    let target = Ratio::difference(value, bound)?.into_poly()?;
    let terms = SosTerms::new(&target, bounds)?;

    if !strict
        && bounds.len() == 2
        && let Some(threshold) = &threshold
        && let Some(result) = quadratic_ray_minimum(
            bounds,
            target.clone().add(Poly::constant(threshold.clone()))?,
            threshold,
            measures,
        )
    {
        return Some(result);
    }
    if let Some((difference, point)) = terms.counterexample(bounds, strict) {
        let (key, value) = match threshold {
            Some(threshold) => ("value", difference + threshold),
            None => ("difference", difference),
        };
        measure(measures, key, &value);
        let coordinates = bounds
            .iter()
            .zip(point)
            .map(|(b, x)| format!("{} = {}", b.name, q_canonical(&x)))
            .collect::<Vec<_>>()
            .join(", ");
        let witness = if coordinates.is_empty() {
            q_canonical(&value)
        } else {
            format!("{key} {} at {coordinates}", q_canonical(&value))
        };
        return Some(conflict(EXACT, witness));
    }

    if let Some(constant) = target.scalar() {
        return (constant.is_positive() || (!strict && constant.is_zero()))
            .then(|| conditional("the exact polynomial is constant and meets the bound"));
    }
    if propose_sos(&target, bounds, strict) {
        return Some(conditional(
            "an exact rational sum-of-squares certificate meets the bound",
        ));
    }
    None
}

fn quadratic_ray_minimum(
    bounds: &[BoundVariable],
    value: Poly,
    bound: &Q,
    measures: &mut Measures,
) -> Option<Disposition> {
    let [first, second] = bounds else {
        return None;
    };
    let (finite, ray) = if first.range.hi.is_some() {
        (first, second)
    } else {
        (second, first)
    };
    if !ray.range.lo.as_ref().is_some_and(Zero::is_zero) || ray.range.hi.is_some() {
        return None;
    }
    let box_range = finite.range.interval()?;
    let (lo, hi) = (box_range.lo, box_range.hi);
    let ray_atom = Scalar::Variable(ray.symbol.clone());
    let mut coefficients = [Poly::default(), Poly::default(), Poly::default()];
    for (mut monomial, coefficient) in value.0 {
        let degree = monomial.remove(&ray_atom).unwrap_or(0);
        coefficients
            .get_mut(degree as usize)?
            .insert(monomial, coefficient);
    }
    let [c, b, a] = coefficients
        .each_ref()
        .map(|p| p.univariate(&finite.symbol));
    let (a, b, c) = (a?, b?, c?);
    let four_a = a.scale(&q_int(4));

    let mut candidates: BTreeSet<Q> = finite.range.probes().into_iter().collect();
    let mut critical = vec![b.clone(), a.clone(), c.derivative()];
    if !a.is_zero() {
        let bb = b.mul(&b);
        let gcd = four_a.gcd(&bb);
        let reduced_den = four_a.divide(&gcd)?;
        let reduced_num = c.mul(&reduced_den).sub(&bb.divide(&gcd)?);
        critical.push(
            reduced_num
                .derivative()
                .mul(&reduced_den)
                .sub(&reduced_num.mul(&reduced_den.derivative())),
        );
    }
    for poly in critical {
        candidates.extend(poly.rational_roots(&lo, &hi)?);
    }

    let mut best: Option<(Q, Q, Q)> = None;
    for x in candidates {
        if !finite.range.contains(&x) {
            continue;
        }
        let (a_x, b_x, c_x) = (a.eval(&x), b.eval(&x), c.eval(&x));
        if a_x.is_negative() || (a_x.is_zero() && b_x.is_negative()) {
            let mut y = q_one();
            for _ in 0..256 {
                let at = (&a_x * &y + &b_x) * &y + &c_x;
                if &at < bound {
                    measure(measures, "value", &at);
                    return Some(conflict(
                        EXACT,
                        format!(
                            "{} at {} = {}, {} = {}",
                            q_canonical(&at),
                            finite.name,
                            q_canonical(&x),
                            ray.name,
                            q_canonical(&y)
                        ),
                    ));
                }
                y *= q_int(2);
            }
        }
        let y = if a_x.is_positive() && b_x.is_negative() {
            -&b_x / (q_int(2) * &a_x)
        } else {
            q_zero()
        };
        if !ray.range.contains(&y) {
            continue;
        }
        let at = (&a_x * &y + &b_x) * &y + c_x;
        if best.as_ref().is_none_or(|(value, _, _)| at < *value) {
            best = Some((at, x, y));
        }
    }
    let (minimum, x, y) = best?;
    let height = c.sub(&Polynomial::constant(minimum.clone()));
    let discriminant = four_a.mul(&height).sub(&b.mul(&b));
    let certified = a.nonnegative(&lo, &hi)
        && height.nonnegative(&lo, &hi)
        && nonnegative_when_negative(&discriminant, &b, &lo, &hi);
    if certified {
        measure(measures, "minimum", &minimum);
    }
    if &minimum < bound {
        measure(measures, "value", &minimum);
        return Some(conflict(
            EXACT,
            format!(
                "{} at {} = {}, {} = {}",
                q_canonical(&minimum),
                finite.name,
                q_canonical(&x),
                ray.name,
                q_canonical(&y)
            ),
        ));
    }
    certified.then(|| conditional("the attained quadratic minimum meets the declared bound"))
}

#[cfg(test)]
#[test]
fn scaling_probes_share_values_for_equal_opaque_arguments() {
    let scaled = BTreeSet::new();
    let mut probe = ScalingProbe {
        values: BTreeMap::new(),
        functions: BTreeMap::new(),
        seed: 2,
        scaled: &scaled,
        atoms: BTreeMap::new(),
        bound: Vec::new(),
    };
    let function = Function::Parameter("theory".into(), "f".into());
    let sqrt = |n| Scalar::builtin("sqrt", vec![Scalar::int(n)]);
    let first = probe.opaque(&function, &[sqrt(8)]).unwrap();
    let equivalent = Scalar::binary(BinOp::Mul, Scalar::int(2), sqrt(2));
    assert_eq!(probe.opaque(&function, &[equivalent]), Some(first.clone()));
    assert_ne!(probe.opaque(&function, &[sqrt(3)]), Some(first));
}

struct SosTerms(Vec<(Q, Vec<u32>)>);

impl SosTerms {
    fn new(poly: &Poly, bounds: &[BoundVariable]) -> Option<Self> {
        let axes: BTreeMap<_, _> = bounds
            .iter()
            .enumerate()
            .map(|(i, b)| (Scalar::Variable(b.symbol.clone()), i))
            .collect();
        poly.0
            .iter()
            .map(|(monomial, c)| {
                let mut powers = vec![0; bounds.len()];
                for (atom, power) in monomial {
                    if *power > MAX_POWER {
                        return None;
                    }
                    powers[*axes.get(atom)?] = *power;
                }
                Some((c.clone(), powers))
            })
            .collect::<Option<_>>()
            .map(Self)
    }

    fn eval(&self, point: &[Q]) -> Q {
        self.0
            .iter()
            .map(|(coefficient, powers)| {
                powers
                    .iter()
                    .zip(point)
                    .filter(|(k, _)| **k != 0)
                    .fold(coefficient.clone(), |term, (k, x)| term * x.pow(*k as i32))
            })
            .sum()
    }

    fn counterexample(&self, bounds: &[BoundVariable], strict: bool) -> Option<(Q, Vec<Q>)> {
        let grids: Vec<_> = bounds.iter().map(|b| b.range.probes()).collect();
        let middle: Vec<_> = grids
            .iter()
            .zip(bounds)
            .map(|(grid, b)| match (&b.range.lo, &b.range.hi) {
                (Some(lo), Some(hi)) => (lo + hi) / q_int(2),
                _ => grid[0].clone(),
            })
            .collect();
        let mut best = (self.eval(&middle), middle.clone());
        let fails = |q: &Q| q.is_negative() || (strict && q.is_zero());
        if fails(&best.0) {
            return Some(best);
        }
        let mut indices = vec![0; grids.len()];
        for _ in 0..256 {
            let point: Vec<_> = grids
                .iter()
                .zip(&indices)
                .map(|(g, &i)| g[i].clone())
                .collect();
            let value = self.eval(&point);
            if fails(&value) {
                return Some((value, point));
            }
            if value < best.0 {
                best = (value, point);
            }
            let Some(axis) = (0..indices.len())
                .rev()
                .find(|&i| indices[i] + 1 < grids[i].len())
            else {
                break;
            };
            indices[axis] += 1;
            indices[axis + 1..].fill(0);
        }
        if let [axis] = bounds {
            let polynomial = self.0.iter().fold(Polynomial::zero(), |p, (c, k)| {
                let mut term = vec![q_zero(); k[0] as usize + 1];
                term[k[0] as usize] = c.clone();
                p.add(&Polynomial(term))
            });
            let derivative = polynomial.derivative();
            if !derivative.is_zero() {
                let leading = derivative.0.last()?.abs();
                let radius = q_one() + derivative.0.iter().map(|c| c.abs() / &leading).max()?;
                for x in derivative
                    .rational_roots(&(-&radius), &radius)
                    .unwrap_or_default()
                {
                    if axis.range.contains(&x) {
                        let value = polynomial.eval(&x);
                        if fails(&value) {
                            return Some((value, vec![x]));
                        }
                        if value < best.0 {
                            best = (value, vec![x]);
                        }
                    }
                }
            }
        }
        for seed in [&middle, &best.1] {
            let Some(point) = self.approximate_minimum(bounds, seed) else {
                continue;
            };
            if bounds.iter().zip(&point).all(|(b, x)| b.range.contains(x)) {
                let value = self.eval(&point);
                if fails(&value) {
                    return Some((value, point));
                }
            }
        }
        None
    }

    fn approximate_minimum(&self, bounds: &[BoundVariable], seed: &[Q]) -> Option<Vec<Q>> {
        let terms = self
            .0
            .iter()
            .map(|(c, k)| Some((c.to_f64()?, k)))
            .collect::<Option<Vec<_>>>()?;
        let lower: Vec<_> = bounds
            .iter()
            .map(|b| {
                b.range
                    .lo
                    .as_ref()
                    .and_then(ToPrimitive::to_f64)
                    .unwrap_or(f64::NEG_INFINITY)
            })
            .collect();
        let upper: Vec<_> = bounds
            .iter()
            .map(|b| {
                b.range
                    .hi
                    .as_ref()
                    .and_then(ToPrimitive::to_f64)
                    .unwrap_or(f64::INFINITY)
            })
            .collect();
        let evaluate = |x: &[f64], derivative: Option<usize>| -> f64 {
            terms
                .iter()
                .map(|(c, powers)| {
                    let factor = derivative.map_or(1, |i| powers[i]);
                    if factor == 0 {
                        return 0.0;
                    }
                    powers.iter().zip(x).enumerate().fold(
                        c * f64::from(factor),
                        |term, (i, (k, x))| {
                            term * x.powi(*k as i32 - i32::from(derivative == Some(i)))
                        },
                    )
                })
                .sum()
        };
        let mut x = seed
            .iter()
            .map(ToPrimitive::to_f64)
            .collect::<Option<Vec<_>>>()?;
        let mut value = evaluate(&x, None);
        let mut step: f64 = 1.0;
        for _ in 0..80 {
            let gradient: Vec<_> = (0..x.len()).map(|i| evaluate(&x, Some(i))).collect();
            let norm = gradient.iter().map(|g| g.abs()).fold(1.0, f64::max);
            let mut improved = false;
            for _ in 0..20 {
                let next: Vec<_> = x
                    .iter()
                    .zip(&gradient)
                    .enumerate()
                    .map(|(i, (x, g))| (x - step * (g / norm)).clamp(lower[i], upper[i]))
                    .collect();
                let at = evaluate(&next, None);
                if at.is_finite() && at < value {
                    (x, value) = (next, at);
                    step *= 1.5;
                    improved = true;
                    break;
                }
                step *= 0.5;
            }
            if !improved {
                break;
            }
        }
        x.into_iter()
            .zip(bounds)
            .map(|(x, b)| {
                if let Some(lo) = &b.range.lo
                    && lo.to_f64() == Some(x)
                    && b.range.lo_closed
                {
                    return Some(lo.clone());
                }
                if let Some(hi) = &b.range.hi
                    && hi.to_f64() == Some(x)
                    && b.range.hi_closed
                {
                    return Some(hi.clone());
                }
                Q::from_float(x)
            })
            .collect()
    }
}

type SosFactors = Vec<(usize, bool)>;

struct SosBlock {
    factors: SosFactors,
    basis: Vec<Monomial>,
}

fn sos_weight(factors: &SosFactors, bounds: &[BoundVariable]) -> Option<Poly> {
    let mut weight = Poly::constant(q_one());
    for &(axis, lower) in factors {
        let bound = bounds.get(axis)?;
        let variable = Poly::atom(Scalar::Variable(bound.symbol.clone()));
        let factor = if lower {
            variable.add(Poly::constant(-bound.range.lo.clone()?))?
        } else {
            variable
                .scale(q_int(-1))
                .add(Poly::constant(bound.range.hi.clone()?))?
        };
        weight = weight.mul(&factor)?;
    }
    Some(weight)
}

fn gram_terms(n: usize) -> impl Iterator<Item = (usize, usize)> {
    (0..n)
        .map(|i| (i, i))
        .chain((0..n).flat_map(move |i| (0..i).map(move |j| (i, j))))
}

fn monomial_product(a: &Monomial, b: &Monomial) -> Monomial {
    let mut product = a.clone();
    for (atom, power) in b {
        *product.entry(atom.clone()).or_default() += power;
    }
    product
}

fn gram_columns(block: &SosBlock, bounds: &[BoundVariable]) -> Option<Vec<Poly>> {
    let weight = sos_weight(&block.factors, bounds)?;
    gram_terms(block.basis.len())
        .map(|(i, j)| {
            let term = Poly::term(
                monomial_product(&block.basis[i], &block.basis[j]),
                q_int(if i == j { 1 } else { 2 }),
            );
            weight.mul(&term)
        })
        .collect()
}

fn gram_matrix<T: Clone + Default>(n: usize, entries: &[T]) -> Vec<Vec<T>> {
    let mut matrix = vec![vec![T::default(); n]; n];
    for ((i, j), entry) in gram_terms(n).zip(entries) {
        matrix[i][j] = entry.clone();
        matrix[j][i] = entry.clone();
    }
    matrix
}

fn gram_is_psd(mut schur: Vec<Vec<Q>>) -> bool {
    for k in 0..schur.len() {
        let p = (k..schur.len())
            .max_by(|&i, &j| schur[i][i].cmp(&schur[j][j]))
            .expect("remaining pivots");
        schur.swap(k, p);
        for row in &mut schur {
            row.swap(k, p);
        }
        let pivot = schur[k][k].clone();
        if pivot.is_negative() {
            return false;
        }
        if pivot.is_zero() {
            if schur[k][k + 1..].iter().any(|q| !q.is_zero()) {
                return false;
            }
            continue;
        }
        let (leading, trailing) = schur.split_at_mut(k + 1);
        let pivot_row = &leading[k][k + 1..];
        for (row, numerator) in trailing.iter_mut().zip(pivot_row) {
            if numerator.is_zero() {
                continue;
            }
            let factor = numerator / &pivot;
            for (entry, off_diagonal) in row[k + 1..].iter_mut().zip(pivot_row) {
                *entry -= &factor * off_diagonal;
                if rational_bits(entry) > MAX_RATIONAL_BITS {
                    return false;
                }
            }
        }
    }
    true
}

fn verify_sos_certificate(
    target: &Poly,
    bounds: &[BoundVariable],
    blocks: &[SosBlock],
    entries: &[Q],
    strict: bool,
) -> Option<()> {
    let (slack, mut entries) = if strict {
        let (slack, rest) = entries.split_first()?;
        if !slack.is_positive() {
            return None;
        }
        (slack.clone(), rest)
    } else {
        (q_zero(), entries)
    };
    let mut expansion = Poly::constant(slack);
    for block in blocks {
        let n = block.basis.len();
        let columns = gram_columns(block, bounds)?;
        let (gram, rest) = entries.split_at_checked(columns.len())?;
        entries = rest;
        if !gram_is_psd(gram_matrix(n, gram)) {
            return None;
        }
        for (column, coefficient) in columns.into_iter().zip(gram) {
            expansion = expansion.add(column.scale(coefficient.clone()))?;
        }
    }
    (entries.is_empty() && expansion == *target).then_some(())
}

fn sos_basis(axes: &[Scalar], degree: u32, caps: &[u32]) -> Option<Vec<Monomial>> {
    fn extend(
        axes: &[Scalar],
        caps: &[u32],
        degree: u32,
        term: &mut Monomial,
        basis: &mut Vec<Monomial>,
    ) -> Option<()> {
        let Some((atom, rest)) = axes.split_first() else {
            if basis.len() == 40 {
                return None;
            }
            basis.push(term.clone());
            return Some(());
        };
        for k in 0..=degree.min(caps[0]) {
            if k != 0 {
                term.insert(atom.clone(), k);
            }
            extend(rest, &caps[1..], degree - k, term, basis)?;
        }
        term.remove(atom);
        Some(())
    }
    let mut basis = Vec::new();
    extend(axes, caps, degree, &mut Monomial::new(), &mut basis)?;
    Some(basis)
}

fn propose_sos(target: &Poly, bounds: &[BoundVariable], strict: bool) -> bool {
    let degree = target
        .0
        .keys()
        .map(|m| m.values().sum::<u32>())
        .max()
        .unwrap_or(0);
    let axes: Vec<_> = bounds
        .iter()
        .map(|b| Scalar::Variable(b.symbol.clone()))
        .collect();
    let caps: Vec<_> = axes
        .iter()
        .map(|atom| {
            target
                .0
                .keys()
                .filter_map(|m| m.get(atom))
                .copied()
                .max()
                .unwrap_or(0)
                / 2
        })
        .collect();
    if let Some(mut basis) = sos_basis(&axes, degree / 2, &caps) {
        // A missing coefficient reached only by a diagonal forces its entire row to zero.
        loop {
            let mut counts = BTreeMap::<_, usize>::new();
            for (i, j) in gram_terms(basis.len()) {
                *counts
                    .entry(monomial_product(&basis[i], &basis[j]))
                    .or_default() += 1;
            }
            let before = basis.len();
            basis.retain(|m| {
                let square = monomial_product(m, m);
                target.0.contains_key(&square) || counts[&square] > 1
            });
            if basis.len() == before {
                break;
            }
        }
        if search_sos(
            target,
            bounds,
            &[SosBlock {
                factors: vec![],
                basis,
            }],
            strict,
        ) {
            return true;
        }
    }
    let linear: Vec<_> = bounds
        .iter()
        .enumerate()
        .flat_map(|(i, b)| {
            [
                (b.range.lo.is_some(), (i, true)),
                (b.range.hi.is_some(), (i, false)),
            ]
            .into_iter()
            .filter_map(|(finite, factor)| finite.then_some(factor))
        })
        .collect();
    if linear.is_empty() {
        return false;
    }
    let mut weights = vec![vec![]];
    weights.extend(linear.iter().map(|&factor| vec![factor]));
    if degree >= 2 {
        for (i, &a) in linear.iter().enumerate() {
            weights.extend(linear[..i].iter().map(|&b| vec![b, a]));
        }
    }
    let max_caps = vec![degree; axes.len()];
    let blocks = weights
        .into_iter()
        .map(|factors| {
            let basis = sos_basis(&axes, (degree - factors.len() as u32) / 2, &max_caps)?;
            Some(SosBlock { factors, basis })
        })
        .collect::<Option<Vec<_>>>();
    blocks.is_some_and(|blocks| search_sos(target, bounds, &blocks, strict))
}

struct SosEquation {
    pivot: usize,
    coefficients: Vec<Q>,
    value: Q,
}

fn sos_equations(columns: &[Poly], target: &Poly) -> Option<Vec<SosEquation>> {
    let mut rows = BTreeMap::new();
    for (i, column) in columns.iter().enumerate() {
        for (term, coefficient) in &column.0 {
            let row = rows
                .entry(term.clone())
                .or_insert_with(|| vec![q_zero(); columns.len()]);
            row[i] = coefficient.clone();
        }
    }
    if rows.len() > 160 || target.0.keys().any(|term| !rows.contains_key(term)) {
        return None;
    }
    let mut equations: Vec<SosEquation> = Vec::new();
    for (term, mut row) in rows {
        let mut value = target.0.get(&term).cloned().unwrap_or_else(q_zero);
        for prior in &equations {
            let factor = row[prior.pivot].clone();
            if !factor.is_zero() {
                for (c, a) in row.iter_mut().zip(&prior.coefficients) {
                    *c -= &factor * a;
                }
                value -= &factor * &prior.value;
            }
        }
        let Some(pivot) = row.iter().position(|c| !c.is_zero()) else {
            if !value.is_zero() {
                return None;
            }
            continue;
        };
        let divisor = row[pivot].clone();
        for c in &mut row {
            *c /= &divisor;
        }
        value /= divisor;
        if row.iter().chain([&value]).any(|q| rational_bits(q) > 4096) {
            return None;
        }
        equations.push(SosEquation {
            pivot,
            coefficients: row,
            value,
        });
    }
    Some(equations)
}

fn search_sos(target: &Poly, bounds: &[BoundVariable], blocks: &[SosBlock], strict: bool) -> bool {
    let sizes: Vec<_> = blocks.iter().map(|b| b.basis.len()).collect();
    let count = sizes.iter().map(|n| n * (n + 1) / 2).sum::<usize>() + usize::from(strict);
    if count > 1200 {
        return false;
    }
    let mut columns = Vec::with_capacity(count);
    if strict {
        columns.push(Poly::constant(q_one()));
    }
    for block in blocks {
        let Some(block_columns) = gram_columns(block, bounds) else {
            return false;
        };
        columns.extend(block_columns);
    }
    let Some(equations) = sos_equations(&columns, target) else {
        return false;
    };
    let certify = |mut gram: Vec<Q>| {
        for eq in equations.iter().rev() {
            gram[eq.pivot] = q_zero();
            gram[eq.pivot] = &eq.value
                - gram
                    .iter()
                    .zip(&eq.coefficients)
                    .filter(|(x, c)| !x.is_zero() && !c.is_zero())
                    .map(|(x, c)| x * c)
                    .sum::<Q>();
        }
        verify_sos_certificate(target, bounds, blocks, &gram, strict).is_some()
    };
    if certify(vec![q_zero(); count]) {
        return true;
    }

    // Frobenius coordinates give each off-diagonal entry weight two.
    let mut scales = vec![1.0; usize::from(strict)];
    for &n in &sizes {
        scales.extend(gram_terms(n).map(|(i, j)| if i == j { 1.0 } else { 2f64.sqrt() }));
    }
    let Some(affine) = affine_projection(&equations, &scales) else {
        return false;
    };
    let mut iterate = vec![0.0; count];
    for iteration in 0..384 {
        let mut projected = iterate.clone();
        for (axis, offset) in &affine {
            let step = offset - dot(axis, &projected);
            for (x, a) in projected.iter_mut().zip(axis) {
                *x += step * a;
            }
        }
        if matches!(iteration, 0 | 7 | 23 | 63 | 127 | 255 | 383) {
            for denominator in [2.0, 12.0, 120.0, 2520.0, 1e8] {
                let rounded = projected
                    .iter()
                    .zip(&scales)
                    .map(|(x, scale)| {
                        let numerator = (x / scale * denominator).round().to_i128()?;
                        Some(q_rat(numerator, denominator as i128))
                    })
                    .collect::<Option<Vec<_>>>();
                if rounded.is_some_and(&certify) {
                    return true;
                }
            }
        }
        let mut reflected: Vec<_> = projected
            .iter()
            .zip(&iterate)
            .map(|(a, x)| 2.0 * a - x)
            .collect();
        let mut start = usize::from(strict);
        if strict {
            reflected[0] = reflected[0].max(0.0);
        }
        for &n in &sizes {
            let end = start + n * (n + 1) / 2;
            let gram: Vec<_> = reflected[start..end]
                .iter()
                .zip(&scales[start..end])
                .map(|(x, scale)| x / scale)
                .collect();
            let psd = project_psd(gram_matrix(n, &gram));
            for ((i, j), (x, scale)) in
                gram_terms(n).zip(reflected[start..end].iter_mut().zip(&scales[start..end]))
            {
                *x = psd[i][j] * scale;
            }
            start = end;
        }
        for ((x, a), b) in iterate.iter_mut().zip(projected).zip(reflected) {
            *x += b - a;
        }
    }
    false
}

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(a, b)| a * b).sum()
}

fn affine_projection(equations: &[SosEquation], scales: &[f64]) -> Option<Vec<(Vec<f64>, f64)>> {
    let mut basis = Vec::<(Vec<f64>, f64)>::new();
    for equation in equations {
        let mut axis = equation
            .coefficients
            .iter()
            .zip(scales)
            .map(|(a, scale)| Some(a.to_f64()? / scale))
            .collect::<Option<Vec<_>>>()?;
        let mut offset = equation.value.to_f64()?;
        for _ in 0..2 {
            for (previous, value) in &basis {
                let component = dot(&axis, previous);
                for (a, p) in axis.iter_mut().zip(previous) {
                    *a -= component * p;
                }
                offset -= component * value;
            }
        }
        let norm = dot(&axis, &axis).sqrt();
        if !norm.is_finite() || norm < 1e-12 {
            return None;
        }
        axis.iter_mut().for_each(|a| *a /= norm);
        basis.push((axis, offset / norm));
    }
    Some(basis)
}

// Cyclic Jacobi rotations are only used to propose the next Gram matrix.
fn project_psd(mut a: Vec<Vec<f64>>) -> Vec<Vec<f64>> {
    let n = a.len();
    let mut vectors = vec![vec![0.0; n]; n];
    for (i, v) in vectors.iter_mut().enumerate() {
        v[i] = 1.0;
    }
    for _ in 0..12 {
        let mut changed = false;
        for i in 0..n {
            for j in i + 1..n {
                let cross = a[i][j];
                if cross.abs() <= 1e-13 * (1.0 + a[i][i].abs() + a[j][j].abs()) {
                    continue;
                }
                changed = true;
                let delta = 0.5 * (a[j][j] - a[i][i]);
                let tangent = cross / (delta + delta.signum() * delta.hypot(cross));
                let cosine = 1.0 / tangent.hypot(1.0);
                let sine = tangent * cosine;
                a[i][i] -= tangent * cross;
                a[j][j] += tangent * cross;
                a[i][j] = 0.0;
                a[j][i] = 0.0;
                for (k, v) in vectors.iter_mut().enumerate() {
                    (v[i], v[j]) = (cosine * v[i] - sine * v[j], sine * v[i] + cosine * v[j]);
                    if k != i && k != j {
                        let (ki, kj) = (a[k][i], a[k][j]);
                        a[k][i] = cosine * ki - sine * kj;
                        a[k][j] = sine * ki + cosine * kj;
                        a[i][k] = a[k][i];
                        a[j][k] = a[k][j];
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    let positive: Vec<_> = (0..n).map(|i| a[i][i].max(0.0)).collect();
    for (i, j) in gram_terms(n) {
        let entry = (0..n)
            .map(|k| vectors[i][k] * positive[k] * vectors[j][k])
            .sum();
        a[i][j] = entry;
        a[j][i] = entry;
    }
    a
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check::MemoryStore;
    use crate::syntax::{elab::elaborate, parser::parse, resolve::resolve_modules};

    fn findings(source: &str) -> BTreeMap<String, Finding> {
        let source = SourceFile::new("symbolic_test.plumb", source);
        let parsed = parse(&source);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let (resolved, diagnostics) = resolve_modules(&[parsed.module]);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        let (program, diagnostics) = elaborate(resolved, &[source], &MemoryStore::default());
        assert!(
            diagnostics
                .iter()
                .all(|d| d.severity != crate::syntax::diag::Severity::Error),
            "{diagnostics:?}"
        );
        program
            .resolved
            .claims
            .iter()
            .map(|(name, claim)| (name.clone(), evaluate_claim(&program, claim)))
            .collect()
    }

    fn assert_class(finding: &Finding, class: &str) {
        assert_eq!(finding.disposition.class_key(), class, "{finding:?}");
    }

    #[test]
    fn sos_certifies_global_and_weighted_polynomials() {
        let results = findings("
claim boxes : forall x in [-1,1], forall y in [-1,1], x^2 + y^2 >= 0 by sos_certificate
claim quadratic : forall x in (-inf,inf), forall y in (-inf,inf), x^2 - 2*x*y + 2*y^2 + 1 >= 1 by sos_certificate
claim coupled : forall x in (-inf,inf), forall y in (-inf,inf), x^4 - 2*x^2*y + y^2 + x^2 >= 0 by sos_certificate
claim interior : forall x in (-inf,inf), forall y in (-inf,inf), x^4 + y^4 - x^2*y^2 + 1/5 > 0 by sos_certificate
claim univariate : forall x in (-inf,inf), x^4 - 4*x + 3 >= 0 by sos_certificate
claim rank : forall x in (-inf,inf), forall y in (-inf,inf), (x^2 - y^2)^2 >= 0 by sos_certificate
claim ray : forall x in [0,inf), x^3 - 3*x + 2 >= 0 by sos_certificate
claim upper_ray : forall x in (-inf,2], forall y in (-inf,inf), x <= 2 + y^2 by sos_certificate
claim interval : forall x in [0,1], x - x^2 >= 0 by sos_certificate
claim cross : forall x in [0,inf), forall y in (-inf,2], 0 <= x*(2-y) by sos_certificate
claim weighted : forall x in [-1,1], forall y in [-1,1], 1 - x^2 - y^2 >= -1 by sos_certificate
claim many : forall x in [-1,1], forall y in [-1,1], forall z in [-1,1], forall w in [-1,1], (x+y)^2 + (z-w)^2 + 1 > 0 by sos_certificate
claim shifted_motzkin : forall x in [-2,2], forall y in [-2,2], x^4*y^2 + x^2*y^4 - 3*x^2*y^2 + 1 + 1/100 >= 0 by sos_certificate
");
        for name in [
            "boxes",
            "quadratic",
            "coupled",
            "interior",
            "univariate",
            "rank",
            "ray",
            "upper_ray",
            "interval",
            "cross",
            "weighted",
            "many",
            "shifted_motzkin",
        ] {
            assert_class(&results[name], "conditional_result");
        }
    }

    #[test]
    fn sos_returns_exact_witnesses_and_fails_closed() {
        let results = findings("
claim interior : forall x in [-1,1], forall y in [-1,1], x^2 + y^2 - 1/2 >= 0 by sos_certificate
claim stationary : forall x in [0,3], (3*x - 4)^2 > 0 by sos_certificate
claim approximate : forall x in [-2,2], forall y in [-2,2], (x^2-2)^2 + (y-1/3)^2 >= 1/100000 by sos_certificate
claim motzkin : forall x in (-inf,inf), forall y in (-inf,inf), x^4*y^2 + x^2*y^4 - 3*x^2*y^2 + 1 >= 0 by sos_certificate
claim nonpolynomial : forall x in [-30 deg,30 deg], sin(x) >= -1 by sos_certificate
claim hole : forall x in [-1,1], x^2/x >= -1 by sos_certificate
claim empty : forall x in (1,1], x^2 >= 0 by sos_certificate
");
        for name in ["interior", "stationary", "approximate"] {
            assert!(
                matches!(
                    results[name].disposition,
                    Disposition::Evaluated {
                        outcome: Outcome::Conflict { kind: EXACT, .. }
                    }
                ),
                "{:?}",
                results[name]
            );
        }
        assert_eq!(results["interior"].measures["value"], "-1/2");
        assert_eq!(results["stationary"].measures["value"], "0");
        for name in ["motzkin", "nonpolynomial", "hole"] {
            assert_class(&results[name], "unresolved");
        }
        assert!(matches!(
            results["empty"].disposition,
            Disposition::Blocked {
                reason: RefusalReason::DomainViolation,
                ..
            }
        ));
    }

    #[test]
    fn sos_verifier_checks_zero_pivots_coefficients_and_strict_slack() {
        let atom = Scalar::Variable("x".into());
        let blocks = [SosBlock {
            factors: vec![],
            basis: vec![Monomial::new(), BTreeMap::from([(atom.clone(), 1)])],
        }];
        let target = Poly::atom(atom);
        let indefinite = [q_zero(), q_zero(), q_rat(1, 2)];
        assert!(verify_sos_certificate(&target, &[], &blocks, &indefinite, false).is_none());
        let identity = [q_one(), q_zero(), q_zero()];
        assert!(verify_sos_certificate(&target, &[], &blocks, &identity, false).is_none());
        let constant = Poly::constant(q_one());
        assert!(verify_sos_certificate(&constant, &[], &blocks, &identity, false).is_some());
        let zero_slack = [q_zero(), q_one(), q_zero(), q_zero()];
        assert!(verify_sos_certificate(&constant, &[], &blocks, &zero_slack, true).is_none());
    }
    #[test]
    fn symbolic_normalizes_circular_identities() {
        let results = findings("
claim pythagorean : forall x in [-180 deg,inf), sin(x)^2 + cos(x)^2 == 1 by exact_symbolic
claim cos_double : forall x in [-180 deg,180 deg], cos(2*x) == cos(x)^2 - sin(x)^2 by exact_symbolic
claim cos_square : forall x in [-180 deg,180 deg], cos(2*x) == 2*cos(x)^2 - 1 by exact_symbolic
claim sin_double : forall x in [-180 deg,180 deg], sin(2*x) == 2*sin(x)*cos(x) by exact_symbolic
claim higher : forall x in [-180 deg,180 deg], sin(x)^4 - cos(x)^4 == sin(x)^2 - cos(x)^2 by exact_symbolic
claim sin_sum : forall x in [-180 deg,180 deg], forall y in [-180 deg,180 deg], sin(x+y) == sin(x)*cos(y) + cos(x)*sin(y) by exact_symbolic
claim cos_difference : forall x in [-180 deg,180 deg], forall y in [-180 deg,180 deg], cos(x-y) == cos(x)*cos(y) + sin(x)*sin(y) by exact_symbolic
claim sin_odd : forall x in [-180 deg,180 deg], sin(-x) == -sin(x) by exact_symbolic
claim cos_even : forall x in [-180 deg,180 deg], cos(-x) == cos(x) by exact_symbolic
claim tan_ratio : forall x in [-30 deg,30 deg], tan(x) == sin(x)/cos(x) by exact_symbolic
claim sin_bound : forall x in [-180 deg,180 deg], sin(x)^2 <= 1 by exact_symbolic
claim cos_bound : forall x in [-180 deg,180 deg], cos(x)^2 <= 1 by exact_symbolic
claim identity_bound : forall x in [-180 deg,180 deg], sin(x)^2 + cos(x)^2 >= 1 by exact_symbolic
");
        for result in results.values() {
            assert_class(result, "conditional_result");
        }
    }

    #[test]
    fn symbolic_normalizes_guarded_exp_and_log_identities() {
        let results = findings("
claim exp_sum : forall x in (-inf,inf), forall y in (-inf,inf), exp(x+y) == exp(x)*exp(y) by exact_symbolic
claim exp_subject : forall x in (-inf,inf), exp(-x) == 1/exp(x) by exact_symbolic
claim exp_multiple : forall x in (-inf,inf), exp(4*x) == exp(x)^4 by exact_symbolic
claim exp_positive : forall x in (-inf,inf), forall y in (-inf,inf), exp(x)*exp(-y) > 0 by exact_symbolic
claim exp_inverse : forall x in (0,10], exp(ln(x)) == x by exact_symbolic
claim exp_logsum : forall x in (0,inf), forall y in (0,inf), exp(ln(x)+ln(y)) == x*y by exact_symbolic
claim log_inverse : forall x in (-inf,inf), forall y in (-inf,inf), ln(exp(x+y)) == x+y by exact_symbolic
claim log_product : forall x in (0,inf), forall y in (0,inf), ln(x*y) == ln(x)+ln(y) by exact_symbolic
claim log_quotient : forall x in (0,inf), forall y in (0,inf), ln(x/y) == ln(x)-ln(y) by exact_symbolic
claim log_power : forall x in (0,inf), ln(x^4) == 4*ln(x) by exact_symbolic
claim log_positive_factors : forall x in (-inf,inf), forall y in (-inf,inf), ln(exp(x)*exp(y)) == x+y by exact_symbolic
");
        for result in results.values() {
            assert_class(result, "conditional_result");
        }
    }

    #[test]
    fn symbolic_finds_conflicts_and_preserves_transcendental_domains() {
        let results = findings("
claim wrong_trig : forall x in [-180 deg,180 deg], sin(x)^2 + cos(x)^2 == 2 by exact_symbolic
claim wrong_exp : forall x in (-inf,inf), forall y in (-inf,inf), exp(x+y) == exp(x)+exp(y) by exact_symbolic
claim log_crossing : forall x in [-1,1], exp(ln(x)) == x by exact_symbolic
claim log_zero : forall x in [0,1], exp(ln(x)) == x by exact_symbolic
claim log_negative : forall x in [-2,-1], forall y in [-2,-1], ln(x*y) == ln(x)+ln(y) by exact_symbolic
claim log_hidden : forall x in [-1,1], 0*ln(x) == 0 by exact_symbolic
claim tan_crossing : forall x in [-100 deg,100 deg], tan(x) == sin(x)/cos(x) by exact_symbolic
claim tan_hidden : forall x in [0 deg,180 deg], 0*tan(x) == 0 by exact_symbolic
claim sqrt_crossing : forall x in [-1,1], sqrt(x)^2 == x by exact_symbolic
");
        for name in ["wrong_trig", "wrong_exp"] {
            assert_class(&results[name], "conflict");
        }
        for name in [
            "log_crossing",
            "log_zero",
            "log_negative",
            "log_hidden",
            "tan_crossing",
            "tan_hidden",
            "sqrt_crossing",
        ] {
            assert_class(&results[name], "unresolved");
        }
    }
}
