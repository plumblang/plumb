//! Prospective scalar predictions. A feasible witness is separate from an outer enclosure.
use super::*;
use crate::roles::{has_authority, has_theory_authority, theory_grant_authorized};
use plumb_domain::{AuditStatus, AuditSummary, EmpiricalResult, ScopeCoverage};
use plumb_syntax::ir::ResolvedRole;
use serde::Serialize;

mod affine;
pub use affine::{Affine, Loading};
pub mod design;
mod difference;
pub use difference::predict_difference;
mod parameters;
pub mod power;
pub mod score;
pub mod suggest;
use parameters::Parameters;

#[derive(Debug, Clone, Serialize)]
pub struct Prediction {
    pub theory: String,
    pub role: String,
    pub unit: String,
    pub parameters: BTreeMap<String, Parameter>,
    pub witness_obligation: Option<String>,
    pub route: BTreeMap<String, String>,
    pub premises: BTreeSet<String>,
    pub inputs: BTreeSet<String>,
    pub nominal: IntervalBound,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub affine: Option<Affine>,
    pub biases: BTreeMap<String, Bias>,
    pub outer: IntervalBound,
    pub points: Vec<Point>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Parameter {
    pub unit: String,
    pub outer: IntervalBound,
    pub narrowed_by: Option<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct Point {
    pub parameters: BTreeMap<String, String>,
    pub value: Measure,
}

impl Point {
    fn enclosure(&self) -> Option<Interval> {
        match &self.value {
            Measure::Text(_) => self.value.as_rational().map(Interval::point),
            Measure::Interval(range) => range.rationals().map(|(lo, hi)| Interval::new(lo, hi)),
        }
    }
}

#[derive(Debug, Clone, Serialize)]
#[serde(untagged)]
pub enum Adjustment {
    Exact(String),
    Proportional {
        per_unit_gap: String,
        range: IntervalBound,
    },
}

#[derive(Debug, Clone, Serialize)]
pub struct Bias {
    pub coefficient: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub component_loadings: Option<[String; 2]>,
    pub bound: String,
    pub strict: bool,
    pub used_in_audit: bool,
    #[serde(skip)]
    outer: Q,
    #[serde(skip)]
    inner: Q,
    #[serde(skip)]
    weight: Q,
}

#[derive(Debug, Clone, Serialize)]
#[serde(tag = "result", rename_all = "snake_case")]
pub enum Comparison {
    Separated {
        higher: String,
        gap_lower: String,
    },
    Overlap {
        value: String,
        point_indices: BTreeMap<String, usize>,
        adjustments: BTreeMap<String, BTreeMap<String, Adjustment>>,
    },
    Unresolved {
        reason: String,
    },
}

fn detail(error: Halt) -> String {
    match error {
        Halt::DefGuard(g) => g.detail,
        Halt::Blocked(_, _, reason)
        | Halt::WorkLimit(reason)
        | Halt::Failed(reason)
        | Halt::Unresolved(reason) => reason,
    }
}

fn selected_role<'p>(p: &'p ResolvedProgram, query: &str) -> Result<&'p ResolvedRole, String> {
    let mut keys = BTreeSet::new();
    for name in p.roles.keys() {
        if (name == query || canonical(p, name) == query)
            && let Some(key) = p.canonical_role(name)
        {
            keys.insert(key);
        }
    }
    match keys.len() {
        1 => Ok(&p.roles[keys.pop_first().unwrap()]),
        0 => Err(format!(
            "unknown forecast role `{query}`. Declare or import the role in both models"
        )),
        _ => Err(format!("ambiguous forecast role `{query}`")),
    }
}

fn premises(
    program: &ElaboratedProgram,
    theory: &ResolvedTheory,
    plan: &Plan<'_>,
) -> Result<BTreeSet<String>, String> {
    let p = &program.resolved;
    let scopes = crate::roles::authority_scopes(p, "");
    let trusted = has_theory_authority(program, theory);
    let allowed = theory
        .grants
        .iter()
        .filter(|g| theory_grant_authorized(p, &scopes, g, trusted))
        .map(Path::dotted)
        .collect();
    let candidate = theory
        .grants
        .iter()
        .filter(|g| p.candidate_files.contains(&g.span.file) && has_authority(p, &scopes, g))
        .map(Path::dotted)
        .collect();
    if let Some((rule, missing)) = plan.missing_requirement(&BTreeSet::new(), &allowed, &candidate)
    {
        return Err(format!("rule `{}` requires `{missing}`", rule.name));
    }
    let mut out: BTreeSet<_> = theory
        .grants
        .iter()
        .chain(plan.grants().iter().map(|(g, _)| *g))
        .map(|g| canonical(p, &g.dotted()))
        .collect();
    for owner in plan.owners() {
        if let Owner::Reduction(r) = owner {
            out.extend(r.requires.iter().map(|g| canonical(p, &g.dotted())));
        }
    }
    Ok(out)
}

fn biases(
    ctx: &Ctx<'_>,
    plan: &Plan<'_>,
    role: &str,
    scale: &UnitScale,
    findings: &BTreeMap<String, Finding>,
    assumptions: &mut BTreeSet<String>,
) -> Result<BTreeMap<String, Bias>, String> {
    let p = &ctx.program.resolved;
    let one = UnitScale::one();
    let ev = Ev::root(ctx, None, &one);
    let mut shifts = BTreeMap::new();
    for (name, producer) in plan.producers() {
        if name != role && !producer.arm.shared.is_empty() {
            return Err(format!(
                "an intermediate bounded shift on `{name}` must be propagated to `{role}`"
            ));
        }
        for shift in &producer.arm.shared {
            let systematic = &p.bounded[&shift.systematic.dotted()];
            let key = canonical(p, &systematic.name);
            let along = ev
                .real(&shift.along, &Env::new())
                .map_err(|e| e.to_string())?;
            let weight = along
                .exact()
                .ok_or_else(|| format!("the loading on `{key}` must be exact"))?;
            let item = shifts.entry(key).or_insert_with(|| (systematic, q_zero()));
            item.1 += weight;
        }
    }
    let mut result = BTreeMap::new();
    for (key, (systematic, weight)) in shifts {
        assumptions.extend(
            systematic
                .assuming
                .iter()
                .map(|g| canonical(p, &g.dotted())),
        );
        let (bound, fraction, strict) =
            forward::bounded_half_width(ctx, scale, &systematic.bound, &key).map_err(detail)?;
        let bound = bound.ok_or_else(|| format!("`{key}` has no finite systematic limit"))?;
        let suffix = format!(".shared.{}", symbol_id(p, &systematic.name).1);
        let used_in_audit = findings
            .values()
            .any(|f| f.active_biases.iter().any(|b| b.ends_with(&suffix)));
        result.insert(
            key,
            Bias {
                coefficient: q_canonical(&weight),
                component_loadings: None,
                bound: q_canonical(&bound),
                strict,
                used_in_audit,
                inner: &bound * fraction,
                outer: bound,
                weight,
            },
        );
    }
    Ok(result)
}

fn evaluate(ctx: &Ctx<'_>, plan: &Plan<'_>, role: &str, scale: &UnitScale) -> Result<Real, String> {
    rule_validity::scalar(ctx, plan, role)
        .map_err(detail)?
        .unscale_unit(scale)
        .ok_or_else(|| "invalid role unit".into())
}

/// Require the same empirical questions as a receipt comparison. Mathematical
/// obligations can differ between theories without changing the evidence.
pub fn evidence_mismatches(
    left: &BTreeMap<String, Finding>,
    right: &BTreeMap<String, Finding>,
) -> BTreeMap<String, &'static str> {
    fn evidence(
        findings: &BTreeMap<String, Finding>,
    ) -> BTreeMap<&String, (&Finding, &ComparisonRecord)> {
        findings
            .iter()
            .filter_map(|(id, f)| match &f.disposition {
                Disposition::Evaluated {
                    outcome: Outcome::Compared { record },
                } => Some((id, (f, record))),
                _ => None,
            })
            .collect()
    }
    let (a, b) = (evidence(left), evidence(right));
    let mut differences = BTreeMap::new();
    for id in a.keys().chain(b.keys()).copied().collect::<BTreeSet<_>>() {
        let detail = match (a.get(id), b.get(id)) {
            (Some((lf, lr)), Some((rf, rr))) => {
                let Some((_, detail)) = crate::comparison_mismatch(lf, lr, rf, rr) else {
                    continue;
                };
                detail
            }
            _ => "Only one audit evaluated this comparison.",
        };
        differences.insert(id.clone(), detail);
    }
    if a.is_empty() && b.is_empty() {
        differences.insert("<scope>".into(), "No empirical comparison was evaluated.");
    }
    differences
}

fn accepted<'a>(
    program: &'a ElaboratedProgram,
    name: &str,
    audit: &AuditSummary,
) -> Result<&'a ResolvedTheory, String> {
    let p = &program.resolved;
    if audit.empirical != EmpiricalResult::Agreement
        || audit.coverage != ScopeCoverage::Complete
        || !matches!(
            audit.status,
            AuditStatus::Consistent | AuditStatus::Accommodation | AuditStatus::Unaffected
        )
    {
        return Err(format!(
            "`{name}` has no complete accepted audit on this scope ({})",
            audit.status.as_str()
        ));
    }
    let theory = p
        .theories
        .get(name)
        .ok_or_else(|| format!("unknown theory `{name}`"))?;
    if audit.tested_domain.theory != theory.name || !audit.tested_domain.fixed.is_empty() {
        return Err("the surviving domain must come from the selected unrestricted audit".into());
    }
    Ok(theory)
}

pub fn predict(
    program: &ElaboratedProgram,
    name: &str,
    query: &str,
    audit: &AuditSummary,
    findings: &BTreeMap<String, Finding>,
) -> Result<Prediction, String> {
    let p = &program.resolved;
    let theory = accepted(program, name, audit)?;
    let declared = selected_role(p, query)?;
    let role = &declared.name;
    if !declared.coordinates.is_empty() {
        return Err(format!(
            "`{role}` needs coordinates. Define a scalar statistic first"
        ));
    }
    let (unit, scale) = consistency::declared_unit(&p.units, &declared.ty)
        .ok_or_else(|| format!("`{role}` needs a scalar unit"))?;
    let plan = Plan::for_model(
        program,
        ModelRef::Theory(theory),
        std::slice::from_ref(role),
    )
    .map_err(|err| match err {
        PlanError::Missing { detail, .. } | PlanError::Ambiguous { detail, .. } => detail,
    })?
    .for_obligation("");
    let mut premises = premises(program, theory, &plan)?;
    let mut inputs = BTreeSet::new();
    for target in crate::graph::forecast_inputs(program, &plan) {
        let key = match target {
            Target::Premise(_, path) => {
                premises.insert(canonical(p, &path.dotted()));
                continue;
            }
            Target::Node(
                Node::Observable(ref n)
                | Node::Fit(ref n)
                | Node::Artifact(ref n)
                | Node::Table(ref n),
            ) => n,
            Target::FitOutput(f, _) => &f.name.text,
            Target::Artifact(n)
            | Target::InlineTable(n, _)
            | Target::InlineRows(n)
            | Target::Release(n) => n,
            _ => continue,
        };
        let (module, symbol) = symbol_id(p, key);
        inputs.insert(if module == "<entry>" {
            symbol
        } else {
            format!("{module}.{symbol}")
        });
    }
    let route = plan
        .producers()
        .map(|(role, producer)| (canonical(p, role), canonical(p, producer.owner.name())))
        .collect();
    let parameters = Parameters::read(program, theory, audit, findings)?;
    let mut ctx = Ctx::new(program);
    ctx.set_globals(parameters.outer);
    let bindings = theory
        .params
        .iter()
        .filter_map(|param| {
            let (lo, hi) = param.bounds.as_ref()?;
            Some((param.name.text.as_str(), vec![lo, hi]))
        })
        .collect();
    rule_validity::check_scalar(&ctx, &plan, role, &bindings).map_err(detail)?;
    let nominal = evaluate(&ctx, &plan, role, &scale)?.iv();
    let affine = Affine::read(program, &plan, role, &scale);
    let nominal = affine::tighten(nominal, &affine, &parameters.report)?;
    let biases = biases(&ctx, &plan, role, &scale, findings, &mut premises)?;
    let radius: Q = biases.values().map(|b| b.weight.abs() * &b.outer).sum();
    let outer = IntervalBound::exact(&(&nominal.lo - &radius), &(&nominal.hi + &radius));
    let points = parameters
        .points
        .into_iter()
        .filter_map(|(globals, values)| {
            let mut ctx = Ctx::new(program);
            consistency::require_domain_point(&ctx, Some(theory), || globals.clone().into_iter())
                .ok()?;
            ctx.set_globals(globals);
            let centre = evaluate(&ctx, &plan, role, &scale).ok()?.iv();
            Some(Point {
                parameters: values,
                value: if centre.is_point() {
                    q_canonical(&centre.lo).into()
                } else {
                    IntervalBound::exact(&centre.lo, &centre.hi).into()
                },
            })
        })
        .collect();
    Ok(Prediction {
        theory: name.to_owned(),
        role: canonical(p, role),
        unit,
        parameters: parameters.report,
        witness_obligation: audit.tested_domain.witness_obligation.clone(),
        route,
        inputs,
        premises,
        nominal: IntervalBound::exact(&nominal.lo, &nominal.hi),
        affine,
        biases,
        outer,
        points,
    })
}

impl Prediction {
    fn inner_radius(&self) -> Q {
        self.biases
            .values()
            .map(|b| b.weight.abs() * &b.inner)
            .sum()
    }

    fn attainable(&self, point: &Point) -> Option<Interval> {
        if self
            .biases
            .values()
            .any(|b| b.used_in_audit && !b.weight.is_zero())
        {
            return None;
        }
        // At one feasible assignment the nominal value c is enclosed. Intersect
        // [c - radius, c + radius] over every c to certify a common target.
        let centre = point.enclosure()?;
        let radius = self.inner_radius();
        let (lo, hi) = (centre.hi - &radius, centre.lo + radius);
        (lo <= hi).then(|| Interval::new(lo, hi))
    }

    fn adjustments(&self, point: &Point, value: &Q) -> Option<BTreeMap<String, Adjustment>> {
        let centre = point.enclosure()?;
        let radius = self.inner_radius();
        self.biases
            .iter()
            .map(|(name, b)| {
                // Every shift uses the same signed gap. The weighted factors
                // sum to one whenever a displacement is possible.
                let factor = if radius.is_zero() {
                    q_zero()
                } else {
                    b.weight.signum() * &b.inner / &radius
                };
                let at_lo = &factor * (value - &centre.lo);
                let at_hi = &factor * (value - &centre.hi);
                let size = at_lo.abs().max(at_hi.abs());
                if size > b.inner || (b.strict && size == b.inner) {
                    return None;
                }
                let change = if at_lo == at_hi {
                    Adjustment::Exact(q_canonical(&at_lo))
                } else {
                    let (lo, hi) = if factor.is_positive() {
                        (at_hi, at_lo)
                    } else {
                        (at_lo, at_hi)
                    };
                    Adjustment::Proportional {
                        per_unit_gap: q_canonical(&factor),
                        range: IntervalBound::exact(&lo, &hi),
                    }
                };
                Some((name.clone(), change))
            })
            .collect()
    }
}

pub fn compare(a: &Prediction, b: &Prediction) -> Comparison {
    let unresolved = |reason: &str| Comparison::Unresolved {
        reason: reason.to_owned(),
    };
    if (a.role.as_str(), &a.unit) != (b.role.as_str(), &b.unit) || a.theory == b.theory {
        return unresolved("select two different theories for the same physical role and unit");
    }
    let (Some((alo, ahi)), Some((blo, bhi))) = (a.outer.rationals(), b.outer.rationals()) else {
        return unresolved("could not read both certified enclosures");
    };
    for (side, gap) in [(a, alo - bhi), (b, blo - ahi)] {
        if gap.is_positive() {
            return Comparison::Separated {
                higher: side.theory.clone(),
                gap_lower: q_canonical(&gap),
            };
        }
    }
    for (i, left) in a.points.iter().enumerate() {
        let Some(x) = a.attainable(left) else {
            continue;
        };
        for (j, right) in b.points.iter().enumerate() {
            let Some(common) = b.attainable(right).and_then(|y| x.intersection(&y)) else {
                continue;
            };
            let value = common.midpoint();
            if let (Some(u), Some(v)) = (a.adjustments(left, &value), b.adjustments(right, &value))
            {
                return Comparison::Overlap {
                    value: q_canonical(&value),
                    point_indices: BTreeMap::from([(a.theory.clone(), i), (b.theory.clone(), j)]),
                    adjustments: BTreeMap::from([(a.theory.clone(), u), (b.theory.clone(), v)]),
                };
            }
        }
    }
    unresolved(
        "the outer bounds intersect without a certified common prediction at the available audit witnesses",
    )
}
