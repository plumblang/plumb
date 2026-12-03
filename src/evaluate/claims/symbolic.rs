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
    if bounds.is_empty()
        && let (Some(a), Some(b)) = (
            left.interval(&BTreeMap::new()),
            right.interval(&BTreeMap::new()),
        )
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
    if ratio.num.is_zero() {
        return matches!(op, CmpOp::Eq | CmpOp::Le | CmpOp::Ge).then_some(());
    }
    if op == CmpOp::Eq {
        return None;
    }
    let strict = matches!(op, CmpOp::Lt | CmpOp::Gt | CmpOp::Ne);
    let has_sign = |negative| {
        let sign = if negative { q_int(-1) } else { q_one() };
        prove_poly_sign(&ratio.den.scale(sign.clone()), bounds, false)
            && prove_poly_sign(&ratio.num.scale(sign), bounds, strict)
    };
    (has_sign(false)
        || has_sign(true)
        || (op == CmpOp::Ne && {
            prove_poly_sign(&ratio.num, bounds, true)
                || prove_poly_sign(&ratio.num.scale(q_int(-1)), bounds, true)
        }))
    .then_some(())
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
        Scalar::Call(f, args) => {
            let args = args
                .iter()
                .map(|a| norm(a, budget))
                .collect::<Option<Vec<_>>>()?;
            if let [a] = args.as_slice() {
                match (f, a) {
                    (Function::Exp, Scalar::Call(Function::Ln, inner))
                    | (Function::Ln, Scalar::Call(Function::Exp, inner))
                        if inner.len() == 1 =>
                    {
                        return Some(inner[0].clone());
                    }
                    (Function::Ln, Scalar::Power(u, k))
                        if k.number()
                            .and_then(integer)
                            .is_some_and(|k| k.unsigned_abs() <= MAX_POWER)
                            && prove_scalar_sign(u, bounds, true) =>
                    {
                        return Some(Scalar::binary(
                            BinOp::Mul,
                            *k.clone(),
                            Scalar::call(Function::Ln, vec![*u.clone()]),
                        ));
                    }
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
    if let [bound] = bounds {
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
        Scalar::Call(Function::Pi | Function::Parsec, args) => args.is_empty(),
        Scalar::Call(Function::Choice, args) if matches!(args.as_slice(), [g,a,b] if defined_on(g, bounds) && defined_on(a, bounds) && defined_on(b, bounds)) => {
            true
        }
        Scalar::Call(Function::Choice | Function::Elementary(_), _) | Scalar::Integral { .. } => {
            let vars = bounds
                .iter()
                .map(|b| Some((b.symbol.clone(), b.range.interval()?)))
                .collect::<Option<BTreeMap<_, _>>>();
            vars.and_then(|vars| value.interval(&vars)).is_some()
        }
        _ => false,
    }
}

fn prove_scalar_sign(value: &Scalar, bounds: &[BoundVariable], strict: bool) -> bool {
    if let Scalar::Call(Function::Exp, args) = value
        && let [u] = args.as_slice()
    {
        return defined_on(u, bounds);
    }
    let Some(ratio) = Ratio::of(value) else {
        return false;
    };
    if prove_poly_sign(&ratio.num, bounds, strict) && prove_poly_sign(&ratio.den, bounds, true) {
        return true;
    }
    let vars = bounds
        .iter()
        .map(|bound| Some((bound.symbol.clone(), bound.range.interval()?)))
        .collect::<Option<BTreeMap<_, _>>>();
    vars.and_then(|vars| value.interval(&vars))
        .is_some_and(|iv| iv.lo.is_positive() || (!strict && iv.lo.is_zero()))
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
        let (None, mut prop, mut scope) = self.goal(expand)? else {
            return None;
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
    let nonzero = |poly: &Poly| {
        prove_poly_sign(poly, scales, true) || prove_poly_sign(&poly.scale(q_int(-1)), scales, true)
    };
    let mut result = Certificate::Holds;
    value.visit_while(&mut |expr| {
        if result == Certificate::Fails {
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
            Scalar::Power(base, exp) if exp.exact().is_some_and(|p| p.is_negative()) => base,
            _ => return true,
        };
        if scales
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
        if !depends(den) {
            return true;
        }
        let Some(ratio) = Ratio::of(den) else {
            result = Certificate::Unknown;
            return false;
        };
        if ratio.num.is_zero() {
            result = Certificate::Fails;
            return false;
        }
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

pub(super) fn scaling_outputs(
    expand: &Expand<'_>,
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
    if let Some(bridge) = expand.program.bridges.get(&target) {
        let theory = expand.theory(&bridge.theory, parameters.clone())?;
        return bridge
            .arms
            .iter()
            .map(|arm| {
                let locals = binders(arm.binders.iter().map(|b| b.text.as_str()).collect());
                let scope = Scope {
                    locals,
                    theory: Some(theory.clone()),
                    bridge: Some(bridge),
                    ..Scope::default()
                };
                Some((arm.label.dotted(), expand.scalar(&arm.body, &scope)?))
            })
            .collect();
    }
    if let Some(theory) = expand.program.theories.get(&target) {
        let instance = expand.theory(&target, parameters.clone())?;
        return theory
            .defs
            .iter()
            .map(|(name, def)| {
                let scope = Scope {
                    locals: binders(param_names(&def.params)),
                    theory: Some(instance.clone()),
                    ..Scope::default()
                };
                Some((name.clone(), expand.scalar(&def.body, &scope)?))
            })
            .collect();
    }
    let def = &expand.program.defs.get(&target)?.def;
    let scope = Scope {
        locals: binders(param_names(&def.params)),
        ..Scope::default()
    };
    Some(vec![(target, expand.scalar(&def.body, &scope)?)])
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

// TODO(kernel-ceilings): generalize sos_certificate beyond 2-variable box x quadratic-ray Sturm
// checks to certified exact-rational Gram-matrix SOS (proposer SDP + kernel LDLT), and expand
// exact_symbolic to trigonometric/transcendental identities with explicit domain checks.
pub(super) fn sos_claim(problems: &[Problem], measures: &mut Measures) -> Option<Disposition> {
    let [problem] = problems else { return None };
    let (value, minimum_bound) = match problem.comparison.links.as_slice() {
        [(CmpOp::Ge, rhs)] => (&problem.comparison.first, rhs),
        [(CmpOp::Le, rhs)] => (rhs, &problem.comparison.first),
        _ => return None,
    };
    let bound = minimum_bound.exact()?;
    let [first, second] = problem.bounds.as_slice() else {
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
    if !defined_on(value, &problem.bounds) {
        return None;
    }
    let mut coefficients = [Poly::default(), Poly::default(), Poly::default()];
    for (mut monomial, coefficient) in Ratio::of(value)?.into_poly()?.0 {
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
        let (a_x, b_x, c_x) = (a.eval(&x), b.eval(&x), c.eval(&x));
        if a_x.is_negative() || (a_x.is_zero() && b_x.is_negative()) {
            let mut y = q_one();
            for _ in 0..256 {
                let at = (&a_x * &y + &b_x) * &y + &c_x;
                if at < bound {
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
    if minimum < bound {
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
