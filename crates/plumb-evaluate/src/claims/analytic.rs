use super::*;
use crate::num::{
    INTERVAL_BITS, INTERVAL_RETRY_BITS, with_interval_attempt, with_quadrature_budget,
    with_quadrature_stop,
};

#[doc(hidden)]
pub fn interval_claim(
    certified_quadrature: bool,
    problems: &[Problem],
    measures: &mut Measures,
) -> Option<Disposition> {
    let [problem] = problems else {
        if certified_quadrature
            || problems.is_empty()
            || problems
                .iter()
                .any(|problem| contains_integral(&problem.comparison))
        {
            return None;
        }
        let boxes = problems
            .iter()
            .map(ParameterBox::new)
            .collect::<Option<Vec<_>>>()?;
        let point_only = boxes.iter().all(|cell| cell.vars.is_empty());
        let mut last = None;
        for bits in std::iter::once(INTERVAL_BITS).chain(INTERVAL_RETRY_BITS) {
            let mut attempt = Measures::new();
            let (result, capped) =
                with_interval_attempt(bits, || parameter_box_search(false, &boxes, &mut attempt));
            let retry = point_only && is_bound_too_loose(&result);
            if retry && capped && bits > INTERVAL_BITS && last.is_some() {
                break;
            }
            last = Some((result, attempt));
            if !retry || capped {
                break;
            }
        }
        let (result, attempt) = last?;
        measures.extend(attempt);
        return Some(result);
    };
    let cell = ParameterBox::new(problem)?;
    let Problem { bounds, comparison } = problem;
    if certified_quadrature && !bounds.is_empty() {
        let (result, _) = with_interval_attempt(INTERVAL_BITS, || {
            parameter_box_search(true, &[cell], measures)
        });
        return Some(result);
    }
    let mut last = None;
    for bits in std::iter::once(INTERVAL_BITS).chain(INTERVAL_RETRY_BITS) {
        let mut attempt = Measures::new();
        let (result, capped) = with_interval_attempt(bits, || {
            interval_comparison_attempt(
                certified_quadrature,
                comparison,
                bounds,
                &cell.vars,
                &mut attempt,
            )
        });
        if let Some(result) = result {
            let retry = is_bound_too_loose(&result);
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
    if !bounds.is_empty() && !contains_integral(comparison) && is_bound_too_loose(&result) {
        let (result, _) = with_interval_attempt(INTERVAL_BITS, || {
            parameter_box_search(false, &[cell], measures)
        });
        return Some(result);
    }
    measures.extend(attempt);
    Some(result)
}

fn contains_integral(comparison: &Comparison) -> bool {
    std::iter::once(&comparison.first)
        .chain(comparison.links.iter().map(|(_, rhs)| rhs))
        .any(Scalar::contains_integral)
}

struct ParameterBox<'a> {
    problem: &'a Problem,
    vars: BTreeMap<String, Interval>,
}

impl<'a> ParameterBox<'a> {
    fn new(problem: &'a Problem) -> Option<Self> {
        let vars = problem
            .bounds
            .iter()
            .map(|bound| {
                if bound.kind == QuantifierKind::Exists || bound.range.is_empty() {
                    return None;
                }
                Some((bound.symbol.clone(), bound.range.interval()?))
            })
            .collect::<Option<_>>()?;
        Some(Self { problem, vars })
    }
}

fn is_bound_too_loose(result: &Disposition) -> bool {
    matches!(
        result,
        Disposition::Evaluated {
            outcome: Outcome::Unresolved {
                reason: UnresolvedReason::BoundTooLoose,
                ..
            }
        }
    )
}

/// Bisects the parameter boxes until every cell certifies its comparison or one cell refutes it.
/// Integrals are only evaluated, under a shared panel budget, for `certified_quadrature`.
fn parameter_box_search(
    certified_quadrature: bool,
    boxes: &[ParameterBox<'_>],
    measures: &mut Measures,
) -> Disposition {
    use std::collections::VecDeque;

    const MAX_BOXES: usize = 1024;
    const MAX_BOX_DEPTH: u32 = 40;
    const MAX_PANELS: usize = 16_384;
    const PANELS_PER_INTEGRAL: usize = 64;

    let widths: Vec<BTreeMap<_, _>> = boxes
        .iter()
        .map(|cell| {
            // A certified error encloses one unknown value. A counterexample must
            // fail for every allowed error at the same physical arguments.
            cell.problem
                .bounds
                .iter()
                .filter(|b| b.kind == QuantifierKind::Forall)
                .map(|b| (b.symbol.as_str(), cell.vars[&b.symbol].width()))
                .collect()
        })
        .collect();
    let mut queue: VecDeque<_> = boxes
        .iter()
        .enumerate()
        .map(|(case, cell)| (case, cell.vars.clone(), 0))
        .collect();
    let mut panels = MAX_PANELS;
    let mut leaves = 0;
    let mut undecided = 0;
    let mut visited = 0;
    let mut capped = false;
    while let Some((case, vars, depth)) = queue.pop_front() {
        if visited == MAX_BOXES || panels == 0 {
            undecided += 1 + queue.len();
            capped = true;
            break;
        }
        visited += 1;
        let Problem { bounds, comparison } = boxes[case].problem;
        let mut cell_measures = Measures::new();
        let (result, used) = with_quadrature_budget(panels, PANELS_PER_INTEGRAL, || {
            interval_comparison_attempt(
                certified_quadrature,
                comparison,
                bounds,
                &vars,
                &mut cell_measures,
            )
        });
        panels -= used;
        match result {
            Some(
                result @ Disposition::Evaluated {
                    outcome: Outcome::Conflict { .. },
                },
            ) => {
                measures.extend(cell_measures);
                if boxes.len() > 1 {
                    measure(
                        measures,
                        "counterexample.family_case",
                        &q_int(case as i128 + 1),
                    );
                }
                for bound in bounds.iter().filter(|b| b.kind == QuantifierKind::Forall) {
                    enclosure(
                        measures,
                        &format!("counterexample.{}", bound.name),
                        &vars[&bound.symbol],
                    );
                }
                return result;
            }
            Some(Disposition::Evaluated {
                outcome: Outcome::ConditionalResult { .. },
            }) => {
                leaves += 1;
                if depth == 0 && boxes.len() == 1 {
                    measures.extend(cell_measures);
                }
                continue;
            }
            Some(Disposition::Evaluated {
                outcome:
                    Outcome::Unresolved {
                        reason: UnresolvedReason::BoundTooLoose,
                        ..
                    },
            }) if certified_quadrature => {
                let (certificate, used) =
                    with_quadrature_budget(panels, PANELS_PER_INTEGRAL, || {
                        super::taylor::certificate(comparison, &vars)
                    });
                panels -= used;
                match certificate {
                    Certificate::Holds => {
                        leaves += 1;
                        continue;
                    }
                    Certificate::Fails => {
                        for bound in bounds {
                            enclosure(
                                measures,
                                &format!("counterexample.{}", bound.name),
                                &vars[&bound.symbol],
                            );
                        }
                        return conflict(
                            ENCLOSURE,
                            "Taylor models of the comparison fail throughout a parameter cell"
                                .into(),
                        );
                    }
                    Certificate::Unknown => {}
                }
            }
            _ => {}
        }
        let split = vars
            .iter()
            .filter(|(k, v)| !v.is_point() && widths[case].contains_key(k.as_str()))
            .max_by_key(|(k, v)| v.width() / &widths[case][k.as_str()]);
        if let Some((k, v)) = split.filter(|_| depth < MAX_BOX_DEPTH) {
            let mid = v.midpoint();
            let mut left = vars.clone();
            left.insert(k.clone(), Interval::new(v.lo.clone(), mid.clone()));
            let mut right = vars.clone();
            right.insert(k.clone(), Interval::new(mid, v.hi.clone()));
            queue.push_back((case, left, depth + 1));
            queue.push_back((case, right, depth + 1));
        } else {
            undecided += 1;
        }
    }
    let limit = || {
        let limit = if panels == 0 {
            format!("{MAX_PANELS} quadrature panels")
        } else {
            format!("{MAX_BOXES} parameter cells")
        };
        unresolved(
            UnresolvedReason::WorkLimit,
            &format!(
                "the box search used its limit of {limit} before deciding the full parameter box; narrow the box or split the claim into smaller boxes"
            ),
        )
    };
    if !certified_quadrature {
        measure(
            measures,
            "enclosure.parameter_boxes",
            &q_int(visited as i128),
        );
        measure(measures, "enclosure.certified_boxes", &q_int(leaves));
        return if undecided == 0 {
            conditional(if boxes.len() == 1 {
                "validated enclosures meet the comparison on every cell of the parameter box"
            } else {
                "validated enclosures meet the comparison in every family case"
            })
        } else if capped {
            limit()
        } else {
            unresolved(
                UnresolvedReason::BoundTooLoose,
                if boxes.len() == 1 {
                    "the bounded box search could not decide the full parameter box"
                } else {
                    "the bounded box search could not decide every family case"
                },
            )
        };
    }
    measure(
        measures,
        "quadrature.parameter_boxes",
        &q_int(visited as i128),
    );
    measure(measures, "quadrature.certified_boxes", &q_int(leaves));
    measure(
        measures,
        "quadrature.panels",
        &q_int((MAX_PANELS - panels) as i128),
    );
    if undecided == 0 {
        conditional("validated quadrature enclosures meet the comparison over the parameter box")
    } else if capped {
        limit()
    } else {
        unresolved(
            UnresolvedReason::BoundTooLoose,
            "the bounded quadrature search could not decide the full parameter box",
        )
    }
}

#[doc(hidden)]
pub fn interval_comparison_attempt(
    certified_quadrature: bool,
    comparison: &Comparison,
    bounds: &[BoundVariable],
    vars: &BTreeMap<String, Interval>,
    measures: &mut Measures,
) -> Option<Disposition> {
    let stop_bound = |value: &Scalar| {
        let Scalar::Integral { lo, hi, .. } = value else {
            return None;
        };
        let [(op @ (CmpOp::Lt | CmpOp::Le | CmpOp::Gt | CmpOp::Ge), rhs)] =
            comparison.links.as_slice()
        else {
            return None;
        };
        if lo.exact().is_none() || hi.exact().is_none() || rhs.contains_integral() {
            return None;
        }
        Some((*op, rhs))
    };
    let mut right_hint = None;
    let (mut left, first) = if certified_quadrature
        && let Scalar::Call(Function::Abs, args) = &comparison.first
        && let [Scalar::Difference(value, target)] = args.as_slice()
    {
        let first = if !target.contains_integral()
            && let Some((op, rhs)) = stop_bound(value)
        {
            let right = rhs.interval(vars)?;
            let center = target.interval(vars)?;
            right_hint = Some(right.clone());
            with_quadrature_stop(
                move |total| {
                    interval_comparison(&total.sub(&center).abs(), op, &right)
                        != Certificate::Unknown
                },
                || value.interval(vars),
            )?
        } else {
            value.interval(vars)?
        };
        let target = target.interval(vars)?;
        (first.sub(&target).abs(), first)
    } else {
        let first = if certified_quadrature && let Some((op, rhs)) = stop_bound(&comparison.first) {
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
                if bounds.is_empty() && width <= tolerance {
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
            lo: Rc::new(rewrite(lo, replace)),
            hi: Rc::new(rewrite(hi, replace)),
            body: Rc::new(rewrite(body, replace)),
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
                | Function::Pi | Function::UnitPi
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
