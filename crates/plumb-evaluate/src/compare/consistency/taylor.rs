use super::*;
use crate::compare::{MAX_BOX_DIMENSIONS, Tm};
use crate::num::{Exponents, TaylorModel};

/// Order of the Taylor models of the free parameter coordinates.
const ORDER: u8 = 4;

/// Budgets and shared bounded-offset constraints that a Taylor-model enclosure tries to exclude.
pub(super) struct Exclusion<'c, 'b> {
    pub cuts: &'c BTreeMap<Option<&'b [usize]>, (&'b Budget, Q)>,
    pub shared: Option<&'c [BoxConstraint<'b>]>,
    pub joint_defect: &'c Q,
}

pub(super) enum Escalation {
    /// Every point of the box fails a budget; the joint score enclosure over the box.
    Excluded(Interval),
    /// The minimizer of the joint enclosure, proposed for the ordinary point check.
    Undecided(Option<Vec<Interval>>),
}

/// Residuals of the selected rows as affine forms in bounded coordinates.
struct Forms {
    residuals: Vec<Vec<Real>>,
    responses: Vec<Vec<Vec<Real>>>,
    univariate: Vec<Option<Univariate>>,
}

/// A coordinate t whose monomials are powers of one normalized parameter u of axis `axis`:
/// t * radius = sum of c * s_k(u), with s_k(u) = u^k for odd k and 2 u^k - 1 for even k.
struct Univariate {
    axis: usize,
    radius: Q,
    members: Vec<(u8, Q)>,
}

impl Univariate {
    /// A parameter value u in [-1, 1] at which the coordinate equals t, or is closest to it at an end.
    fn solve(&self, t: &Q) -> Q {
        let target = t * &self.radius;
        let gap = |u: &Q| {
            self.members.iter().fold(-&target, |sum, (k, c)| {
                let power = (0..*k).fold(q_one(), |p, _| p * u);
                let s = if k % 2 == 0 {
                    power * q_int(2) - q_one()
                } else {
                    power
                };
                sum + c * s
            })
        };
        let (mut lo, mut hi) = (-q_one(), q_one());
        let (g_lo, g_hi) = (gap(&lo), gap(&hi));
        if g_lo.is_positive() == g_hi.is_positive() {
            return if g_lo.abs() <= g_hi.abs() { lo } else { hi };
        }
        for _ in 0..64 {
            let mid = (&lo + &hi) / q_int(2);
            if gap(&mid).is_positive() == g_lo.is_positive() {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        (lo + hi) / q_int(2)
    }
}

/// Every non-constant monomial u^e of the Taylor models over a parameter box becomes one coordinate in
/// [-1, 1] (u^e in [0, 1] when every exponent is even), so the forms enclose the residuals for every u
/// in the box; truncation and model remainders stay in the residual intervals. Exactly collinear
/// responses share one coordinate, since a sum of independent box coordinates sweeps exactly a box of
/// summed radius.
fn residual_forms(
    runs: &[ObsRun],
    plan: &Plan<'_>,
    params: &Parameters,
    cx: &Ctx<'_>,
    domain: &[Interval],
    max_columns: usize,
) -> Option<Forms> {
    let mut globals = Env::new();
    let mut axes = Vec::new();
    for (name, value) in params.values(domain) {
        let axis = params.names.iter().position(|n| n == &name);
        let model = match axis {
            Some(j) if !domain[j].is_point() => {
                let coordinate = TaylorModel::variable(axes.len(), &domain[j], ORDER);
                axes.push(j);
                match params.pi_pow[j] {
                    0 => coordinate,
                    pi_pow => {
                        coordinate.mul(&TaylorModel::constant(&Real::tracked(q_one(), pi_pow).iv()))
                    }
                }
            }
            _ => TaylorModel::constant(&value.iv()),
        };
        globals.insert(name, Tm::new(model));
    }
    if axes.is_empty() {
        return None;
    }
    let mut models = Vec::new();
    let definitions = DefinitionMemo::default();
    for run in runs {
        for &i in &run.selected {
            let prediction = Prediction::for_row(run, i, plan)
                .ok()?
                .evaluate_with_memo::<Tm>(cx, &globals, Some(&definitions))
                .ok()?;
            models.push(TaylorModel::constant(&run.vals[i].iv()).sub(prediction.scalar()?));
        }
    }
    let rows = models.len();
    let mut constants: Vec<Interval> = models
        .iter()
        .map(|m| Interval::point(m.constant_term()).add(m.remainder()))
        .collect();
    let mut monomials: BTreeMap<Exponents, Vec<Q>> = BTreeMap::new();
    for (row, model) in models.iter().enumerate() {
        for (e, c) in model.terms().filter(|(e, _)| !e.is_empty()) {
            let column = monomials
                .entry(e.clone())
                .or_insert_with(|| vec![q_zero(); rows]);
            if e.iter().all(|k| k % 2 == 0) {
                // c u^e = c/2 + (c/2) t with t = 2 u^e - 1 in [-1, 1].
                let half = c / q_int(2);
                constants[row] = constants[row].add(&Interval::point(half.clone()));
                column[row] = half;
            } else {
                column[row] = c.clone();
            }
        }
    }
    // Direction -> (summed radius, member monomials with their pivots).
    type Merged = BTreeMap<Vec<Q>, (Q, Vec<(Exponents, Q)>)>;
    let mut merged = Merged::new();
    for (e, column) in monomials {
        let Some(pivot) = column.iter().find(|c| !c.is_zero()).cloned() else {
            continue;
        };
        let direction = column.iter().map(|c| c / &pivot).collect();
        let (radius, members) = merged
            .entry(direction)
            .or_insert_with(|| (q_zero(), Vec::new()));
        *radius += pivot.abs();
        members.push((e, pivot));
    }
    let mut columns: Vec<(Vec<Q>, Option<Univariate>)> = merged
        .into_iter()
        .map(|(direction, (radius, members))| {
            let var = members[0].0.len() - 1;
            let univariate = members
                .iter()
                .all(|(e, _)| e.len() == var + 1 && e[..var].iter().all(|&k| k == 0))
                .then(|| Univariate {
                    axis: axes[var],
                    radius: radius.clone(),
                    members: members.into_iter().map(|(e, c)| (e[var], c)).collect(),
                });
            (
                direction.into_iter().map(|c| c * &radius).collect(),
                univariate,
            )
        })
        .collect();
    columns.sort_by_cached_key(|(c, _)| std::cmp::Reverse(c.iter().map(Signed::abs).sum::<Q>()));
    // Coordinates beyond the box limit are enclosed row by row.
    for (column, _) in columns.drain(max_columns.min(columns.len())..) {
        for (constant, c) in constants.iter_mut().zip(column) {
            *constant = constant.add(&Interval::new(-c.abs(), c.abs()));
        }
    }
    let mut forms = Forms {
        residuals: Vec::new(),
        responses: Vec::new(),
        univariate: Vec::new(),
    };
    let mut offset = 0;
    let columns: Vec<_> = columns
        .into_iter()
        .map(|(c, univariate)| {
            forms.univariate.push(univariate);
            c
        })
        .collect();
    for run in runs {
        let span = offset..offset + run.selected.len();
        forms.residuals.push(
            constants[span.clone()]
                .iter()
                .cloned()
                .map(Real::from_interval)
                .collect(),
        );
        forms.responses.push(
            columns
                .iter()
                .map(|c| c[span.clone()].iter().cloned().map(Real::Exact).collect())
                .collect(),
        );
        offset = span.end;
    }
    Some(forms)
}

/// A Taylor-model enclosure of the residuals over `domain` excludes it when some block budget fails
/// throughout the box, or no shared bounded offset satisfies every budget. Otherwise the minimizer of
/// the joint enclosure gives a point for the ordinary witness check; only that check can admit it.
/// Any evaluation failure gives no information.
#[allow(clippy::too_many_arguments)]
pub(super) fn escalate(
    runs: &[ObsRun],
    plan: &Plan<'_>,
    params: &Parameters,
    blocks: &Blocks,
    cx: &mut Ctx<'_>,
    domain: &[Interval],
    exclusion: &Exclusion<'_, '_>,
) -> Escalation {
    let undecided = Escalation::Undecided(None);
    let Some(room) = MAX_BOX_DIMENSIONS
        .checked_sub(blocks.bounded_dimensions())
        .filter(|&room| room > 0)
    else {
        return undecided;
    };
    cx.forget_parameter_calls();
    cx.set_globals(params.values(domain).collect());
    let Some(forms) = residual_forms(runs, plan, params, cx, domain, room) else {
        return undecided;
    };
    let blocks = blocks.with_bounded_columns(&forms.responses, "taylor");
    let Ok(grams) = blocks.grams(forms.residuals) else {
        return undecided;
    };
    let all: Vec<_> = (0..runs.len()).collect();
    let range = |ids: &[usize], defect: &Q| {
        blocks
            .range(&grams, ids.iter().copied(), true)
            .ok()
            .map(|score| super::super::factors::with_defect(score, defect))
    };
    let mut excluded = false;
    for (group, (budget, defect)) in exclusion.cuts {
        let Some(score) = range(group.unwrap_or(&all), defect) else {
            return undecided;
        };
        excluded |= budget.rejects(&score.lo);
    }
    if !excluded && let Some(shared) = exclusion.shared {
        excluded = matches!(
            blocks.check_shared_box_feasibility(&grams, shared, &all, true),
            Ok(BoxFeasibility::Infeasible)
        );
    }
    if excluded {
        return match range(&all, exclusion.joint_defect) {
            Some(joint) => Escalation::Excluded(joint),
            None => undecided,
        };
    }
    let Some(minimizer) = blocks.argmin(&grams, 0..runs.len(), true) else {
        return undecided;
    };
    let first = blocks.bounded_dimensions() - forms.univariate.len();
    let mut point: Vec<_> = domain
        .iter()
        .map(|d| Interval::point(d.midpoint()))
        .collect();
    let mut placed = BTreeSet::new();
    // Columns run from the widest response down, so each axis follows its dominant coordinate.
    for (t, coordinate) in minimizer[first..].iter().zip(&forms.univariate) {
        if let Some(coordinate) = coordinate
            && placed.insert(coordinate.axis)
        {
            let d = &domain[coordinate.axis];
            let x = d.midpoint() + (&d.hi - &d.lo) / q_int(2) * coordinate.solve(t);
            let inner = &params.inner[coordinate.axis];
            point[coordinate.axis] = Interval::point(x.clamp(inner.lo.clone(), inner.hi.clone()));
        }
    }
    Escalation::Undecided(Some(point))
}
