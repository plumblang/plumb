use super::*;
use crate::evaluate::num::{
    INTERVAL_BITS, INTERVAL_RETRY_BITS, with_interval_attempt, with_quadrature_stop,
};

pub(super) fn interval_claim(
    certified_quadrature: bool,
    problems: &[Problem],
    measures: &mut Measures,
) -> Option<Disposition> {
    let [Problem { bounds, comparison }] = problems else {
        return None;
    };
    if certified_quadrature && !bounds.is_empty() {
        return None;
    }
    let vars = bounds
        .iter()
        .map(|b| {
            if b.kind != QuantifierKind::Forall || b.range.is_empty() {
                return None;
            }
            Some((b.symbol.clone(), b.range.interval()?))
        })
        .collect::<Option<BTreeMap<_, _>>>()?;
    let mut last = None;
    for bits in std::iter::once(INTERVAL_BITS).chain(INTERVAL_RETRY_BITS) {
        let mut attempt = Measures::new();
        let (result, capped) = with_interval_attempt(bits, || {
            interval_comparison_attempt(
                certified_quadrature,
                comparison,
                bounds,
                &vars,
                &mut attempt,
            )
        });
        if let Some(result) = result {
            let retry = matches!(
                result,
                Disposition::Evaluated {
                    outcome: Outcome::Unresolved {
                        reason: UnresolvedReason::BoundTooLoose,
                        ..
                    }
                }
            );
            if retry && capped && bits > INTERVAL_BITS && last.is_some() {
                break;
            }
            last = Some((result, attempt));
            if !retry || capped {
                break;
            }
        } else if last.is_none() || capped {
            break;
        }
    }
    let (result, attempt) = last?;
    measures.extend(attempt);
    Some(result)
}

fn interval_comparison_attempt(
    certified_quadrature: bool,
    comparison: &Comparison,
    bounds: &[BoundVariable],
    vars: &BTreeMap<String, Interval>,
    measures: &mut Measures,
) -> Option<Disposition> {
    let mut right_hint = None;
    let (mut left, first) = if certified_quadrature
        && let Scalar::Call(Function::Abs, args) = &comparison.first
        && let [Scalar::Difference(value, target)] = args.as_slice()
    {
        let first = value.interval(vars)?;
        let target = target.interval(vars)?;
        (first.sub(&target).abs(), first)
    } else {
        let first = if certified_quadrature
            && let Scalar::Integral { .. } = &comparison.first
            && let [(op @ (CmpOp::Lt | CmpOp::Le | CmpOp::Gt | CmpOp::Ge), rhs)] =
                comparison.links.as_slice()
            && !rhs.contains_integral()
        {
            let op = *op;
            let right = rhs.interval(vars)?;
            right_hint = Some(right.clone());
            with_quadrature_stop(
                move |total| interval_comparison(total, op, &right) != Certificate::Unknown,
                || comparison.first.interval(vars),
            )?
        } else {
            comparison.first.interval(vars)?
        };
        (first.clone(), first)
    };
    enclosure(measures, "value", &first);
    let mut all_hold = true;
    let mut quadrature_overlap = false;
    for (index, (lhs, op, rhs)) in comparison.pairs().enumerate() {
        let right = right_hint.take().or_else(|| rhs.interval(vars))?;
        let mut result = interval_comparison(&left, op, &right);
        if certified_quadrature && op == CmpOp::Eq && result == Certificate::Unknown {
            let certified = if lhs.contains_integral() || rhs.contains_integral() {
                let enclosure = left.hull(&right);
                let width = enclosure.width();
                let tolerance = QuadTolerance::standard().width_for(&enclosure);
                if width <= tolerance {
                    measure(
                        measures,
                        &format!("equality.{index}.max_separation"),
                        &width,
                    );
                    measure(measures, &format!("equality.{index}.tolerance"), &tolerance);
                    quadrature_overlap = true;
                    true
                } else {
                    false
                }
            } else {
                prove_pair(lhs, op, rhs, bounds).is_some()
            };
            if certified {
                result = Certificate::Holds;
            }
        }
        if result == Certificate::Fails {
            return Some(conflict(
                ENCLOSURE,
                format!("{} {op:?} {}", format_box(&left), format_box(&right)),
            ));
        }
        all_hold &= result == Certificate::Holds;
        left = right;
    }
    Some(if all_hold && quadrature_overlap {
        conditional(
            "the quadrature enclosures overlap and bound the separation within the reported tolerance",
        )
    } else if all_hold {
        conditional("the validated enclosures meet the declared comparison")
    } else {
        unresolved(
            UnresolvedReason::BoundTooLoose,
            "the enclosures do not decide the comparison",
        )
    })
}

fn probe_points(bounds: &[BoundVariable], test: &mut impl FnMut(&Symbols) -> bool) -> bool {
    fn recurse(
        bounds: &[BoundVariable],
        points: &mut Symbols,
        test: &mut impl FnMut(&Symbols) -> bool,
        remaining: &mut usize,
    ) -> bool {
        if *remaining == 0 {
            return false;
        }
        let Some((bound, rest)) = bounds.split_first() else {
            *remaining -= 1;
            return test(points);
        };
        for point in bound.range.probes() {
            points.insert(bound.symbol.clone(), Scalar::Number(point));
            if recurse(rest, points, test, remaining) {
                return true;
            }
        }
        points.remove(&bound.symbol);
        false
    }
    recurse(bounds, &mut Symbols::new(), test, &mut 256)
}

pub(super) fn probe_conflict(problem: &Problem) -> Option<String> {
    let mut witness = None;
    probe_points(&problem.bounds, &mut |points| {
        if let Some((Certificate::Fails, detail)) = check_points(&problem.comparison, points) {
            witness = Some(detail);
            true
        } else {
            false
        }
    });
    witness
}

pub(super) fn finite_claim(
    verb: Option<Verb>,
    problems: &[Problem],
    witnesses: &Symbols,
    measures: &mut Measures,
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
                return Some(blocked(
                    RefusalReason::MissingAssumption,
                    "a quantified variable has no declared witness",
                ));
            }
        };
        let value = middle(&problem.comparison).interval(&point_intervals(&points))?;
        enclosure(measures, "value", &value);
        return Some(match check_points(&problem.comparison, &points)? {
            (Certificate::Fails, detail) => conflict(ENCLOSURE, detail),
            _ => unresolved(
                UnresolvedReason::BoundTooLoose,
                "the witness does not certify a violation of the envelope",
            ),
        });
    }

    let mut upper: Option<Interval> = None;
    for problem in problems {
        let vars: BTreeMap<_, _> = problem
            .bounds
            .iter()
            .map(|bound| {
                Some((
                    bound.symbol.clone(),
                    Interval::point(bound.range.hi.clone()?),
                ))
            })
            .collect::<Option<_>>()?;
        let (_, bound) = problem.comparison.links.last()?;
        let bound = bound
            .exact_at(
                &vars
                    .iter()
                    .map(|(name, iv)| (name.clone(), Scalar::Number(iv.lo.clone())))
                    .collect(),
            )
            .map(Interval::point)
            .or_else(|| bound.interval(&vars))?;
        upper = Some(upper.map_or_else(|| bound.clone(), |iv| iv.max(&bound)));
    }
    if let Some(upper) = &upper {
        if upper.is_point() {
            measure(measures, "bound", &upper.lo);
        } else {
            enclosure(measures, "bound", upper);
        }
    }

    for problem in problems {
        if let Some(witness) = probe_conflict(problem) {
            return Some(conflict(ENCLOSURE, witness));
        }
    }

    let mut proved = true;
    for problem in problems {
        if monotone_envelope(problem) {
            continue;
        }
        for (left, op, right) in problem.comparison.pairs() {
            proved &= prove_pair(left, op, right, &problem.bounds) == Some(());
        }
    }
    Some(if proved {
        conditional("the finite envelope holds throughout the declared domains")
    } else {
        unresolved(
            UnresolvedReason::BoundTooLoose,
            "the finite envelope could not be certified throughout the declared domains",
        )
    })
}

fn middle(comparison: &Comparison) -> &Scalar {
    if let [(_, value), (_, _)] = comparison.links.as_slice() {
        value
    } else {
        &comparison.first
    }
}

pub(super) fn rewrite(value: &Scalar, replace: &impl Fn(&Scalar) -> Option<Scalar>) -> Scalar {
    if let Some(value) = replace(value) {
        return value;
    }
    let binary = |op, a, b| Scalar::binary(op, rewrite(a, replace), rewrite(b, replace));
    match value {
        Scalar::Sum(a, b) => binary(BinOp::Add, a, b),
        Scalar::Difference(a, b) => binary(BinOp::Sub, a, b),
        Scalar::Product(a, b) => binary(BinOp::Mul, a, b),
        Scalar::Quotient(a, b) => binary(BinOp::Div, a, b),
        Scalar::Power(a, b) => binary(BinOp::Pow, a, b),
        Scalar::Call(f, args) => Scalar::call(
            f.clone(),
            args.iter().map(|arg| rewrite(arg, replace)).collect(),
        ),
        Scalar::Integral {
            variable,
            lo,
            hi,
            body,
        } => Scalar::Integral {
            variable: variable.clone(),
            lo: Box::new(rewrite(lo, replace)),
            hi: Box::new(rewrite(hi, replace)),
            body: Box::new(rewrite(body, replace)),
        },
        _ => value.clone(),
    }
}

fn monotone_envelope(problem: &Problem) -> bool {
    let ([bound], [(CmpOp::Le, mid), (CmpOp::Le, upper)]) = (
        problem.bounds.as_slice(),
        problem.comparison.links.as_slice(),
    ) else {
        return false;
    };
    let Some(panel) = bound.range.interval() else {
        return false;
    };
    let lower = &problem.comparison.first;
    let depends = |value: &Scalar| {
        let mut depends = false;
        value.visit(&mut |expr| {
            depends |= matches!(expr, Scalar::Variable(name) if name == &bound.symbol);
        });
        depends
    };
    if depends(lower) || depends(upper) {
        return false;
    }
    let endpoint = |at: &Q| {
        rewrite(mid, &|value| {
            matches!(value, Scalar::Variable(name) if name == &bound.symbol)
                .then(|| Scalar::Number(at.clone()))
        })
    };
    let certified = |lhs: &Scalar, rhs: &Scalar| {
        lhs.interval(&BTreeMap::new())
            .zip(rhs.interval(&BTreeMap::new()))
            .is_some_and(|(a, b)| {
                a.hi <= b.lo || Ratio::difference(lhs, rhs).is_some_and(|d| d.num.is_zero())
            })
    };
    if !certified(lower, &endpoint(&panel.lo)) || !certified(&endpoint(&panel.hi), upper) {
        return false;
    }
    let step = panel.width() / q_int(16);
    (0..16).all(|i| {
        let lo = &panel.lo + &step * q_int(i);
        let hi = &lo + &step;
        let jets = BTreeMap::from([(bound.symbol.clone(), Jet6::var(Interval::new(lo, hi)))]);
        mid.jet(&jets).is_some_and(|j| !j.c[1].lo.is_negative())
    })
}

impl<'a> Checker<'a> {
    pub(super) fn asymptotic(
        &self,
        expand: &Expand<'a>,
        measures: &mut Measures,
    ) -> Option<Disposition> {
        let Goal::Prop(Prop::Limit { var, to, lhs, rhs }) = &self.claim.goal else {
            return None;
        };
        let mut scope = Scope {
            parameters: expand.parameter_bindings.clone(),
            ..Scope::default()
        };
        if !is_inf(to) {
            return None;
        }
        scope
            .locals
            .insert(var.text.clone(), Scalar::Variable(var.text.clone()));
        let lhs = expand.scalar(lhs, &scope)?;
        let mut functions = BTreeSet::new();
        let mut direct_arguments = true;
        lhs.visit(&mut |value| {
            if let Scalar::Call(Function::Parameter(_, name), args) = value {
                functions.insert(name.clone());
                direct_arguments &= matches!(
                    args.as_slice(),
                    [Scalar::Variable(argument)] if *argument == var.text
                );
            }
        });
        if !direct_arguments
            || functions
                .iter()
                .any(|name| !self.remainder_is_bounded(name, &var.text))
        {
            return Some(blocked(
                RefusalReason::MissingAssumption,
                "no applicable boundedness premise for the remainder function",
            ));
        }
        if !asymptotically_defined(&lhs, &var.text) {
            return None;
        }
        // Checked arguments were validated on the tail above; only the body carries the limit.
        let lhs = without_checks(&lhs);
        let ratio = Ratio::of(&lhs)?;
        let (den_order, den_lead) = leading_order(&ratio.den, &var.text)??;
        // A leading denominator with only an upper bound can oscillate through zero.
        let den_lead = den_lead?;
        let limit = match leading_order(&ratio.num, &var.text)? {
            None => q_zero(),
            Some((order, _)) if order < den_order => q_zero(),
            Some((order, coefficient)) if order == den_order => coefficient? / den_lead,
            _ => return None,
        };
        let rhs = expand.scalar(rhs, &scope)?.exact()?;
        measure(measures, "limit", &limit);
        Some(if limit == rhs {
            conditional("the leading asymptotic ratio equals the declared limit")
        } else {
            conflict(
                EXACT,
                format!(
                    "the exact limit is {}, expected {}",
                    q_canonical(&limit),
                    q_canonical(&rhs)
                ),
            )
        })
    }

    fn remainder_is_bounded(&self, name: &str, variable: &str) -> bool {
        self.assumptions
            .by_kind(AssumptionKind::MathematicalPremise)
            .iter()
            .any(|assumption| bounded_remainder_statement(&assumption.statement, name, variable))
    }
}

fn bounded_remainder_statement(statement: &str, name: &str, variable: &str) -> bool {
    let statement = statement.split_whitespace().collect::<Vec<_>>().join(" ");
    let statement = statement.strip_suffix('.').unwrap_or(&statement);
    let lower = statement.to_ascii_lowercase();
    if ["not ", "unbounded", "diverg", "unrestricted"]
        .iter()
        .any(|word| lower.contains(word))
    {
        return false;
    }
    let constant =
        |text, nonnegative| constant_premise_expression(text, name, variable, nonnegative);
    let bound = if let Some((call, inequality)) = statement
        .strip_prefix('|')
        .and_then(|rest| rest.split_once('|'))
    {
        if call.replace(' ', "") != format!("{name}({variable})") {
            return false;
        }
        inequality
            .trim_start()
            .strip_prefix("<=")
            .or_else(|| inequality.trim_start().strip_prefix('≤'))
    } else {
        lower.find(" is bounded by ").and_then(|i| {
            let subject = &statement[..i];
            let subject = if lower[..i].starts_with("the remainder ") {
                &subject["the remainder ".len()..]
            } else {
                subject
            };
            (subject == name).then(|| &statement[i + " is bounded by ".len()..])
        })
    };
    let Some(bound) = bound else { return false };
    if let Some((bound, threshold)) = bound.split_once(" beyond ") {
        return constant(bound, true) && constant(threshold, false);
    }
    if let Some((bound, tail)) = bound.split_once(" for all ") {
        let threshold = tail.strip_prefix(variable).and_then(|tail| {
            let tail = tail.trim_start();
            tail.strip_prefix(">=")
                .or_else(|| tail.strip_prefix('≥'))
                .or_else(|| tail.strip_prefix('>'))
        });
        return constant(bound, true) && threshold.is_some_and(|text| constant(text, false));
    }
    constant(bound, true)
}

fn constant_premise_expression(text: &str, name: &str, variable: &str, nonnegative: bool) -> bool {
    fn lower(expr: &Expr, name: &str, variable: &str) -> Option<Scalar> {
        match &expr.kind {
            ExprKind::Number(number) => Some(Scalar::Number(q_from_decimal(number)?)),
            ExprKind::Name(path) if path.segments.len() == 1 => {
                let symbol = &path.segments[0].text;
                (symbol != variable
                    && symbol != name
                    && !matches!(
                        symbol.to_ascii_lowercase().as_str(),
                        "inf" | "infinity" | "nan"
                    ))
                .then(|| Scalar::Variable(symbol.clone()))
            }
            ExprKind::Unary {
                op: UnOp::Neg,
                operand,
            } => Some(Scalar::binary(
                BinOp::Mul,
                Scalar::int(-1),
                lower(operand, name, variable)?,
            )),
            ExprKind::Binary {
                op: op @ (BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Pow),
                lhs,
                rhs,
            } => Some(Scalar::binary(
                *op,
                lower(lhs, name, variable)?,
                lower(rhs, name, variable)?,
            )),
            _ => None,
        }
    }
    if text.len() > 256 || text.contains("--") {
        return false;
    }
    let (expr, diagnostics) = parse_expr(&SourceFile::new("remainder_bound.plumb", text));
    diagnostics.is_empty()
        && lower(&expr, name, variable).is_some_and(|value| {
            defined_on(&value, &[])
                && value
                    .exact()
                    .is_none_or(|q| !nonnegative || !q.is_negative())
        })
}

fn asymptotically_defined(value: &Scalar, variable: &str) -> bool {
    let eventual_sign = |value: &Scalar| {
        let ratio = Ratio::of(value)?;
        let denominator = leading_order(&ratio.den, variable)??.1?;
        let Some((_, numerator)) = leading_order(&ratio.num, variable)? else {
            return Some(q_zero());
        };
        Some((numerator? / denominator).signum())
    };
    let mut defined = true;
    value.visit(&mut |value| {
        defined &= match value {
            Scalar::Quotient(_, den) => eventual_sign(den).is_some_and(|s| !s.is_zero()),
            Scalar::Call(Function::Mod, args) => {
                matches!(args.as_slice(), [_, modulus] if eventual_sign(modulus).is_some_and(|s| !s.is_zero()))
            }
            Scalar::Power(base, exp) => exp.exact().is_some_and(|power| {
                if power.is_integer() {
                    !power.is_negative() || eventual_sign(base).is_some_and(|s| !s.is_zero())
                } else {
                    eventual_sign(base).is_some_and(|s| s.is_positive())
                }
            }),
            Scalar::Call(Function::Ln | Function::Sqrt | Function::Log10, args) => {
                matches!(args.as_slice(), [arg] if eventual_sign(arg).is_some_and(|s| s.is_positive()))
            }
            Scalar::Number(_) | Scalar::Variable(_) | Scalar::Sum(..) |
            Scalar::Difference(..) | Scalar::Product(..) |
            Scalar::Call(Function::CheckDomain, _) => true,
            Scalar::Call(
                Function::Parameter(..)
                | Function::Abs | Function::Min | Function::Max | Function::Exp
                | Function::Pi | Function::Parsec
                | Function::Compare(_) | Function::And | Function::Or | Function::Not
                | Function::Elementary(Elementary::Sin | Elementary::Cos | Elementary::Sinh
                    | Elementary::Cosh | Elementary::Tanh | Elementary::Atan),
                _,
            ) => true,
            _ => false,
        };
    });
    defined
}

fn without_checks(value: &Scalar) -> Scalar {
    rewrite(value, &|node| match node {
        Scalar::Call(Function::CheckDomain, args) => Some(without_checks(args.last()?)),
        _ => None,
    })
}

type Order = (u32, u32);

fn leading_order(poly: &Poly, variable: &str) -> Option<Option<(Order, Option<Q>)>> {
    let mut orders: BTreeMap<Order, (Q, bool)> = BTreeMap::new();
    for (monomial, coefficient) in &poly.0 {
        let mut power = 0u32;
        let mut log = 0u32;
        let mut unknown = false;
        for (atom, degree) in monomial {
            match atom {
                Scalar::Variable(name) if name == variable => power = power.checked_add(*degree)?,
                Scalar::Call(Function::Ln, args) if matches!(args.as_slice(), [Scalar::Variable(name)] if name == variable) =>
                {
                    log = log.checked_add(*degree)?;
                }
                Scalar::Call(Function::Parameter(..), args) if matches!(args.as_slice(), [Scalar::Variable(name)] if name == variable) =>
                {
                    unknown = true;
                }
                _ => return None,
            }
        }
        let entry = orders
            .entry((power, log))
            .or_insert_with(|| (q_zero(), false));
        if unknown {
            entry.1 = true;
        } else {
            entry.0 += coefficient;
        }
    }
    Some(
        orders
            .into_iter()
            .rev()
            .find_map(|(order, (coefficient, unknown))| {
                if unknown {
                    Some((order, None))
                } else if coefficient.is_zero() {
                    None
                } else {
                    Some((order, Some(coefficient)))
                }
            }),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check::{MemoryStore, check};
    use crate::domain::data::rational::q_from_str;

    #[test]
    fn interval_claim_retries_cancellation_and_quadrature_conflict() {
        let source = r#"
def e_lower = 2.71828182845904523536028747135266249775724709369995
def e_near = 2.718281828459045235360287471352662497757247093699959574966967627724076630353547594571382178525166427427466391932003059921817413596629043573
claim cancellation: exp(1) - e_lower > 0 by interval_enclosure
claim false_integral: integral(x in range(0, 1), exp(1) * x^2) < e_lower / 3 by certified_quadrature
claim beyond_cap: abs(exp(1) - e_near) < 1e-125 by interval_enclosure
claim singular: integral(x in range(0, 1), 1 / x) > 0 by certified_quadrature
"#;
        let report = check(
            &[SourceFile::new("precision.plumb", source)],
            &MemoryStore::default(),
        );
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        let cancel = &report.findings["cancellation"];
        assert_eq!(cancel.disposition.class_key(), "conditional_result");
        assert!(q_from_str(&cancel.measures["value.lo"]).unwrap() > q_zero());
        assert!(matches!(
            report.findings["false_integral"].disposition,
            Disposition::Evaluated {
                outcome: Outcome::Conflict {
                    kind: ENCLOSURE,
                    ..
                }
            }
        ));
        for name in ["beyond_cap", "singular"] {
            assert!(matches!(
                report.findings[name].disposition,
                Disposition::Evaluated {
                    outcome: Outcome::Unresolved {
                        reason: UnresolvedReason::BoundTooLoose,
                        ..
                    }
                }
            ));
        }
        assert!(report.findings["singular"].measures.is_empty());
        assert!(
            q_from_str(&report.findings["beyond_cap"].measures["value.hi"]).unwrap()
                < q_from_str("1e-110").unwrap()
        );
    }

    fn integral_bound(function: Function, bound: Scalar) -> Problem {
        Problem {
            bounds: vec![],
            comparison: Comparison {
                first: Scalar::Integral {
                    variable: "x".into(),
                    lo: Box::new(Scalar::Number(q_zero())),
                    hi: Box::new(Scalar::Number(q_one())),
                    body: Box::new(Scalar::Call(function, vec![Scalar::Variable("x".into())])),
                },
                links: vec![(CmpOp::Lt, bound)],
                first_is_mod: false,
            },
        }
    }

    #[test]
    fn tighter_quadrature_resolves_non_polynomial_conflict() {
        let problem = integral_bound(
            Function::Exp,
            Scalar::Difference(
                Box::new(Scalar::Call(Function::Exp, vec![Scalar::Number(q_one())])),
                Box::new(Scalar::Number(q_one() + q_from_str("1e-15").unwrap())),
            ),
        );
        let (baseline, capped) = with_interval_attempt(INTERVAL_BITS, || {
            interval_comparison_attempt(
                true,
                &problem.comparison,
                &[],
                &BTreeMap::new(),
                &mut Measures::new(),
            )
        });
        assert!(matches!(
            baseline,
            Some(Disposition::Evaluated {
                outcome: Outcome::Unresolved {
                    reason: UnresolvedReason::BoundTooLoose,
                    ..
                }
            })
        ));
        assert!(!capped);
        assert!(matches!(
            interval_claim(true, &[problem], &mut Measures::new()),
            Some(Disposition::Evaluated {
                outcome: Outcome::Conflict {
                    kind: ENCLOSURE,
                    ..
                }
            })
        ));
    }

    #[test]
    fn capped_quadrature_keeps_the_baseline_enclosure() {
        let problem = integral_bound(Function::Sqrt, Scalar::Number(q_rat(2, 3)));
        let mut baseline_measures = Measures::new();
        let (baseline, capped) = with_interval_attempt(INTERVAL_BITS, || {
            interval_comparison_attempt(
                true,
                &problem.comparison,
                &[],
                &BTreeMap::new(),
                &mut baseline_measures,
            )
        });
        assert!(capped);
        assert!(matches!(
            baseline,
            Some(Disposition::Evaluated {
                outcome: Outcome::Unresolved {
                    reason: UnresolvedReason::BoundTooLoose,
                    ..
                }
            })
        ));
        let mut measures = Measures::new();
        assert_eq!(interval_claim(true, &[problem], &mut measures), baseline);
        assert_eq!(measures, baseline_measures);
    }

    #[test]
    fn capped_quadrature_retry_preserves_the_tight_baseline_enclosure() {
        let integral = Scalar::Integral {
            variable: "x".into(),
            lo: Box::new(Scalar::Number(q_zero())),
            hi: Box::new(Scalar::Number(q_one())),
            body: Box::new(Scalar::Quotient(
                Box::new(Scalar::Number(q_one())),
                Box::new(Scalar::Sum(
                    Box::new(Scalar::Variable("x".into())),
                    Box::new(Scalar::Number(q_rat(1, 100_000))),
                )),
            )),
        };
        let target = Scalar::Call(Function::Ln, vec![Scalar::Number(q_int(100_001))]);
        let problem = Problem {
            bounds: vec![],
            comparison: Comparison {
                first: Scalar::Call(
                    Function::Abs,
                    vec![Scalar::Difference(Box::new(integral), Box::new(target))],
                ),
                links: vec![(CmpOp::Lt, Scalar::Number(q_rat(1, 10_000_000_000_000)))],
                first_is_mod: false,
            },
        };
        let mut baseline_measures = Measures::new();
        let (baseline, capped) = with_interval_attempt(INTERVAL_BITS, || {
            interval_comparison_attempt(
                true,
                &problem.comparison,
                &[],
                &BTreeMap::new(),
                &mut baseline_measures,
            )
        });
        assert!(!capped);
        assert!(matches!(
            baseline,
            Some(Disposition::Evaluated {
                outcome: Outcome::Unresolved {
                    reason: UnresolvedReason::BoundTooLoose,
                    ..
                }
            })
        ));

        let mut measures = Measures::new();
        assert_eq!(interval_claim(true, &[problem], &mut measures), baseline);
        let lo = q_from_str(&measures["value.lo"]).unwrap();
        let hi = q_from_str(&measures["value.hi"]).unwrap();
        assert!(hi - lo < q_rat(1, 10_000_000_000));
        assert_eq!(measures, baseline_measures);
    }

    #[test]
    fn quadrature_certifies_kink_and_oscillatory_bounds() {
        let source = r#"
claim kink: integral(x in range(0, 1), abs(x - 1/3)) > 5/18 - 1/1000 by certified_quadrature
claim oscillatory: integral(x in range(0, 1), sin(300 rad * x)) < 1 by certified_quadrature
"#;
        let report = check(
            &[SourceFile::new("quadrature_limits.plumb", source)],
            &MemoryStore::default(),
        );
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        for name in ["kink", "oscillatory"] {
            assert_eq!(
                report.findings[name].disposition.class_key(),
                "conditional_result"
            );
        }
    }

    #[test]
    fn quadrature_certifies_early_distance_and_jhaveri_fluid_ruler() {
        let source = r#"
import std.cosmology.cpl (cpl_chi_integrand, cpl_dm_early)
import std.cosmology.recombination (H100, flrw_light, flrw_q, flrw_vacuum, camb_drag, sound_speed_over_c)
import std.thermo (omega_gamma_of)

def early_distance(): Mpc =
    let x0 = 1 / sqrt(1091) in
    c / H100 * (1 - x0) * integral(u in range(0, 1), cpl_chi_integrand(x0 + (1 - x0) * u, 0.142, 0.00004, 0.31, -0.9, -0.3))

-- Jhaveri et al., arXiv:2604.08530, Tables II–III, at the study's fluid proxy point.
def fluid_shape(a, ac) = 2 / (1 + (a / ac)^(9 / 2))
def fluid_ruler(): Mpc =
    let b = 0.022606 in let bc = 0.149966 in let fc = 0.09 in
    let gamma = omega_gamma_of(2.7255 K) in let light = flrw_light(3.046) in
    let vacuum = flrw_vacuum(0.7087, bc, light, 0) in
    let ac = 1 / (1 + 10^3.54) in let today = fluid_shape(1, ac) in
    let amplitude = fc * flrw_q(ac, bc, light, 0, vacuum) / (ac^4 * (1 - fc * (1 - today))) in
    let drag = 1 / (1 + camb_drag(b, bc)) in
    c / H100 * drag * integral(t in range(0, 1),
        let a = drag * t in
        sound_speed_over_c(a, b, gamma) /
        sqrt(flrw_q(a, bc, light, 0, vacuum) + amplitude * a^4 * (fluid_shape(a, ac) - today)))

claim distance: abs(early_distance() - cpl_dm_early(1090, 0.142, 0.00004, 0.31, -0.9, -0.3)) < 0.005 Mpc
    by certified_quadrature
claim fluid_drag: 140.6 Mpc < fluid_ruler() < 140.9 Mpc by certified_quadrature
claim false_fluid_drag: fluid_ruler() < 140.6 Mpc by certified_quadrature
"#;
        let report = check(
            &[SourceFile::new("early_integrals.plumb", source)],
            &MemoryStore::default(),
        );
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        for name in ["distance", "fluid_drag"] {
            let finding = &report.findings[name];
            assert_eq!(
                finding.disposition.class_key(),
                "conditional_result",
                "{name}: {:?}",
                finding.disposition
            );
        }
        assert!(matches!(
            report.findings["false_fluid_drag"].disposition,
            Disposition::Evaluated {
                outcome: Outcome::Conflict {
                    kind: ENCLOSURE,
                    ..
                }
            }
        ));
    }
}
