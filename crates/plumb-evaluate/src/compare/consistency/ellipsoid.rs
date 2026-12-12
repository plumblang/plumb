use super::*;
use num_traits::ToPrimitive;

/// If r - Wd = b + Ax lies in r'C^-1r <= t for some |d_k| <= h_k, each row u of A^-1
/// gives x_i in -u'b +/- (sqrt(t u'Cu) + sum_k |u'w_k| h_k). Zero columns are unconstrained
/// coordinates, and so is a coordinate that an unbounded systematic moves.
fn coordinate_bounds(joint: &Joint<'_>, cutoff: &Q) -> Option<Vec<(usize, Interval)>> {
    let n = joint.rows.len();
    let (base, columns) = joint.affine(&(0..n).collect::<Vec<_>>())?;
    let active: Vec<_> = columns
        .iter()
        .enumerate()
        .filter(|(_, col)| col.iter().any(|q| !q.is_zero()))
        .collect();
    if active.len() != n {
        return None;
    }
    let matrix: Vec<Vec<_>> = (0..n)
        .map(|row| {
            active
                .iter()
                .map(|(_, c)| Interval::point(c[row].clone()))
                .collect()
        })
        .collect();
    let inverse = crate::linalg::small::inverse(&matrix)?;
    let mut bounds = Vec::new();
    for ((axis, _), row) in active.iter().zip(inverse) {
        let u = row
            .into_iter()
            .map(|x| x.is_point().then_some(x.lo))
            .collect::<Option<Vec<_>>>()?;
        let Some(support) = joint
            .boxes
            .iter()
            .map(|col| {
                let shift = dot(&col.weights, &u).abs();
                if shift.is_zero() {
                    Some(shift)
                } else {
                    col.bound.as_ref().map(|h| shift * h)
                }
            })
            .sum::<Option<Q>>()
        else {
            continue;
        };
        let centre = base
            .iter()
            .zip(&u)
            .fold(Real::int(0), |s, (b, w)| s.sub(&b.scale(w)))
            .iv();
        let variance = joint
            .covariance
            .upper()
            .iter()
            .zip(&u)
            .map(|(r, w)| w * dot(r, &u))
            .sum::<Q>();
        let radius = Interval::point(cutoff * variance).sqrt()?.hi + support;
        bounds.push((
            *axis,
            Interval::new(centre.lo - &radius, centre.hi + radius),
        ));
    }
    Some(bounds)
}

/// For r in the residual box, d in [-1,1]^k and response columns w_k, twice the support
/// minimum of u'(r - Wd) minus u'Cu is a lower bound for min (r - Wd)'C^-1(r - Wd).
/// Floating-point coordinate ascent on the hull of r - Wd proposes u. Only the exact dual
/// inequality, with the exact support sum_k |u'w_k| of the offsets, certifies.
#[doc(hidden)]
pub fn dual_lower(cov: &Matrix, r: &[Interval], offsets: &[Vec<Q>]) -> Option<Q> {
    let floats = cov
        .iter()
        .map(|row| row.iter().map(Q::to_f64).collect::<Option<Vec<_>>>())
        .collect::<Option<Vec<_>>>()?;
    let bounds = r
        .iter()
        .enumerate()
        .map(|(i, v)| {
            let spread = offsets.iter().map(|w| w[i].abs()).sum::<Q>();
            Some(((&v.lo - &spread).to_f64()?, (&v.hi + spread).to_f64()?))
        })
        .collect::<Option<Vec<_>>>()?;
    let mut u = vec![0.; r.len()];
    for _ in 0..24 {
        for (i, row) in floats.iter().enumerate() {
            let off: f64 = row
                .iter()
                .zip(&u)
                .enumerate()
                .filter(|(j, _)| *j != i)
                .map(|(_, (c, w))| c * w)
                .sum();
            let (lo, hi) = bounds[i];
            u[i] = ((lo - off).max(0.) + (hi - off).min(0.)) / row[i];
        }
    }
    let u = u
        .into_iter()
        .map(Q::from_float)
        .collect::<Option<Vec<_>>>()?;
    let support = offsets.iter().map(|w| dot(w, &u).abs()).sum::<Q>();
    Some(
        (u.iter()
            .zip(r)
            .zip(cov)
            .map(|((w, v), row)| {
                let edge = if w.is_negative() { &v.hi } else { &v.lo };
                w * (edge * q_int(2) - dot(row, &u))
            })
            .sum::<Q>()
            - support * q_int(2))
        .max(q_zero()),
    )
}

const SLICES: usize = 16;

/// r'C^-1r <= t implies (e_j'r)^2 <= t C_jj, so each residual row of a feasible point lies in
/// a band widened by that row's bounded responses. Shave every axis the run reads from both
/// ends while a slice's validated residual enclosure misses some band.
#[allow(clippy::too_many_arguments)]
fn contract(
    kernel: &Kernel<'_>,
    plan: &Plan<'_>,
    params: &Parameters,
    integrals: &IntegralMemo,
    (index, run): (usize, &ObsRun),
    cutoff: &Interval,
    cov: &Matrix,
    offsets: &[Vec<Q>],
) -> Vec<(usize, Interval)> {
    let Some(bands) = cov
        .iter()
        .enumerate()
        .map(|(j, row)| {
            let spread = offsets.iter().map(|w| w[j].abs()).sum::<Q>();
            Some(cutoff.mul(&Interval::point(row[j].clone())).sqrt()?.hi + spread)
        })
        .collect::<Option<Vec<_>>>()
    else {
        return Vec::new();
    };
    let axes: Vec<_> = RowPredictionCache::new(kernel, run, index, params)
        .axes
        .into_iter()
        .filter(|&a| !params.outer[a].is_point())
        .collect();
    let mut ctx = kernel.comparison_context();
    ctx.use_graph_quadrature(integrals);
    let mut excluded = |domain: &[Interval]| {
        ctx.set_globals(params.values(domain).collect());
        ctx.forget_parameter_calls();
        kernel.plan_predictions(&ctx, run, plan).is_ok_and(|pred| {
            run.selected
                .iter()
                .zip(pred)
                .zip(&bands)
                .any(|((&j, p), band)| {
                    let r = run.vals[j].sub(&p).iv();
                    &r.lo > band || r.hi < -band
                })
        })
    };
    let mut domain = params.outer.clone();
    for &a in &axes {
        let whole = domain[a].clone();
        let step = whole.width() / q_int(SLICES as i128);
        let slice = |k: usize| {
            let lo = &whole.lo + &step * q_int(k as i128);
            let hi = if k + 1 == SLICES {
                whole.hi.clone()
            } else {
                &lo + &step
            };
            Interval::new(lo, hi)
        };
        let mut at = |k: usize| {
            let mut d = domain.clone();
            d[a] = slice(k);
            !excluded(&d)
        };
        let Some(first) = (0..SLICES).find(|&k| at(k)) else {
            // No slice meets the bands: a bound past the domain empties this projection.
            return vec![(a, Interval::point(&whole.hi + q_one()))];
        };
        let last = (first..SLICES).rev().find(|&k| at(k)).unwrap_or(first);
        domain[a] = Interval::new(slice(first).lo, slice(last).hi);
    }
    axes.into_iter()
        .filter(|&a| domain[a] != params.outer[a])
        .map(|a| (a, domain[a].clone()))
        .collect()
}

#[derive(Clone)]
enum Proof {
    Residual { observation: usize, lower: Q },
    Disjoint { axis: usize },
    Joint(Q),
}

/// Singleton-budget runs the dual bound can test, with each covariance and its bounded
/// responses at full half-width. A derived run's noise is the exact marginal covariance of its
/// primitives.
pub(super) struct DualBlocks(BTreeMap<usize, (CovSandwich, Vec<Vec<Q>>)>);

impl DualBlocks {
    pub(super) fn new(runs: &[ObsRun], budgets: &Budgets) -> Self {
        let mut blocks = BTreeMap::new();
        for (i, run) in runs.iter().enumerate() {
            if !run.shared.is_empty()
                || !run.response_radii.is_empty()
                || run.selected.len() > 64
                || !budgets.0.contains_key(&Some(vec![i]))
            {
                continue;
            }
            let Ok(Some(cov)) = covariance_block(&run.noise, &run.selected, &q_one()) else {
                continue;
            };
            let keys: BTreeSet<_> = run.boxes.iter().map(|b| &b.key).collect();
            let Ok(offsets) = keys
                .into_iter()
                .map(|key| {
                    super::super::systematics::response(run, key, true)?
                        .into_iter()
                        .map(|w| {
                            w.exact()
                                .cloned()
                                .ok_or_else(|| Halt::Failed(String::new()))
                        })
                        .collect::<Run<Vec<_>>>()
                })
                .collect::<Run<Vec<_>>>()
            else {
                continue;
            };
            blocks.insert(i, (cov, offsets));
        }
        Self(blocks)
    }

    /// A certified lower bound on run `i`'s statistic over a residual box and all offsets.
    pub(super) fn lower(&self, i: usize, residual: &[Interval]) -> Option<Q> {
        let (cov, offsets) = self.0.get(&i)?;
        dual_lower(cov.upper(), residual, offsets)
    }
}

pub(super) struct Projection<'a> {
    pub(super) runs: &'a [ObsRun],
    pub(super) budgets: &'a Budgets,
    coordinates: BTreeMap<usize, Vec<(usize, Interval)>>,
    duals: DualBlocks,
}

impl<'a> Projection<'a> {
    pub(super) fn new(
        kernel: &Kernel<'_>,
        runs: &'a [ObsRun],
        plan: &Plan<'_>,
        params: &Parameters,
        budgets: &'a Budgets,
        integrals: &IntegralMemo,
    ) -> Self {
        let duals = DualBlocks::new(runs, budgets);
        let mut coordinates = BTreeMap::new();
        for (&i, (cov, offsets)) in &duals.0 {
            let run = &runs[i];
            let Some(cutoff) = budgets.0[&Some(vec![i])]
                .0
                .iter()
                .map(|c| &c.value.hi)
                .min()
            else {
                continue;
            };
            if run.selected.len() > 4 {
                continue;
            }
            let mut bounds = contract(
                kernel,
                plan,
                params,
                integrals,
                (i, run),
                &Interval::point(cutoff.clone()),
                cov.upper(),
                offsets,
            );
            if let Ok(joint) = Joint::assemble(
                kernel.prog,
                params.clone(),
                std::slice::from_ref(run),
                plan,
                None,
                integrals,
            ) && let Some(affine) = coordinate_bounds(&joint, cutoff)
            {
                bounds.extend(affine);
            }
            if !bounds.is_empty() {
                coordinates.insert(i, bounds);
            }
        }
        Self {
            runs,
            budgets,
            coordinates,
            duals,
        }
    }

    /// The parameter box outside of which some singleton budget fails for every bounded offset.
    pub(super) fn domain(&self, params: &Parameters) -> Option<Vec<Interval>> {
        let all: Vec<_> = (0..self.runs.len()).collect();
        let (domain, sources) = self.restrict(&all, &params.outer).ok()?;
        (!sources.is_empty()).then_some(domain)
    }

    fn restrict(
        &self,
        subset: &[usize],
        outer: &[Interval],
    ) -> Result<(Vec<Interval>, BTreeSet<usize>), Core<Proof>> {
        let mut domain = outer.to_vec();
        let mut sources = BTreeSet::new();
        // Retain the observation order of the original projection.
        for (&i, bounds) in &self.coordinates {
            if !subset.contains(&i) {
                continue;
            }
            for (axis, bound) in bounds {
                let v = &mut domain[*axis];
                let lo = v.lo.clone().max(bound.lo.clone());
                let hi = v.hi.clone().min(bound.hi.clone());
                if lo > hi {
                    sources.insert(i);
                    return Err((
                        sources.into_iter().collect(),
                        Proof::Disjoint { axis: *axis },
                    ));
                }
                if lo != v.lo || hi != v.hi {
                    *v = Interval::new(lo, hi);
                    sources.insert(i);
                }
            }
        }
        Ok((domain, sources))
    }

    fn project(
        &self,
        kernel: &Kernel<'_>,
        plan: &Plan<'_>,
        params: &Parameters,
        subset: &[usize],
        integrals: &IntegralMemo,
    ) -> Result<Vec<Interval>, Core<Proof>> {
        let (domain, mut sources) = self.restrict(subset, &params.outer)?;
        if sources.is_empty() {
            return Ok(domain);
        }
        let mut ctx = kernel.comparison_context();
        ctx.use_graph_quadrature(integrals);
        ctx.set_globals(params.values(&domain).collect());
        for &i in self.duals.0.keys() {
            if !subset.contains(&i) || sources.contains(&i) {
                continue;
            }
            let run = &self.runs[i];
            let Ok(pred) = kernel.plan_predictions(&ctx, run, plan) else {
                continue;
            };
            let residual: Vec<_> = run
                .selected
                .iter()
                .zip(pred)
                .map(|(&i, p)| run.vals[i].sub(&p).iv())
                .collect();
            if let Some(lower) = self.duals.lower(i, &residual)
                && self.budgets.0[&Some(vec![i])].rejects(&lower)
            {
                sources.insert(i);
                return Err((
                    sources.into_iter().collect(),
                    Proof::Residual {
                        observation: i,
                        lower,
                    },
                ));
            }
        }
        Ok(domain)
    }
}

impl Proof {
    fn outcome(self, kernel: &mut Kernel<'_>, params: &Parameters) -> Outcome {
        let reason = match self {
            Self::Residual { observation, lower } => {
                let observed = kernel.cmp.observed[observation].dotted();
                kernel
                    .measures
                    .insert("conditional.chi2.lo".into(), q_canonical(&lower).into());
                kernel
                    .measures
                    .insert("conditional.observed".into(), observed.clone().into());
                format!("{observed} exceeds its budget over the remaining parameter domain")
            }
            Self::Disjoint { axis } => {
                format!(
                    "the budget projections on {} are disjoint",
                    params.names[axis]
                )
            }
            Self::Joint(lower) => {
                kernel
                    .measures
                    .insert("core.chi2_min.lo".into(), q_canonical(&lower).into());
                format!(
                    "the declared budgets have no common witness (joint chi2 >= {})",
                    q_canonical(&lower)
                )
            }
        };
        Outcome::Conflict {
            kind: ConflictKind::CertifiedEnclosure,
            method: EvidenceMethod::StatisticalComparison,
            witness: format!("core [{}]: {reason}", kernel.measures["conflict_core"]),
        }
    }
}

pub(super) enum Seed<'a, 'b> {
    Projected(Option<&'a Joint<'b>>),
    ExactPair([usize; 2], Q),
}

// The caller checks the full covariance. Singleton budgets use principal submatrices
// even when the joint covariance has off-diagonal blocks.
pub(super) fn conflict<'a>(
    kernel: &mut Kernel<'a>,
    projection: &Projection<'_>,
    plan: &'a Plan<'a>,
    params: &Parameters,
    seed: Seed<'_, '_>,
    integrals: &IntegralMemo,
    search: &SearchBudget,
) -> Option<Outcome> {
    let (runs, budgets) = (projection.runs, projection.budgets);
    let (subset, proof, joint, requires_marginals) = match seed {
        Seed::Projected(joint) => {
            let all: Vec<_> = (0..runs.len()).collect();
            let (subset, proof) = projection
                .project(kernel, plan, params, &all, integrals)
                .err()?;
            (subset, proof, joint, false)
        }
        Seed::ExactPair(ids, lower) => (ids.to_vec(), Proof::Joint(lower), None, true),
    };
    let mut marginals = MarginalSubsets::new(kernel, runs, plan, params, budgets, integrals);
    // Keep the exact pair search available when projection alone cannot test
    // omissions against coupled budgets.
    if marginals.is_none()
        && (requires_marginals || (joint.is_none() && matches!(proof, Proof::Disjoint { .. })))
    {
        return None;
    }
    let mut bb_nodes = 0;
    let cores = enumerate_cores(kernel, subset, proof, search, |subset| {
        let domain = match projection.project(kernel, plan, params, subset, integrals) {
            Ok(domain) => domain,
            Err((_, proof)) => return SubsetDecision::Infeasible(proof),
        };
        if let Some(certifier) = &mut marginals {
            let result = certifier.decide(subset, &domain);
            if !matches!(result, SubsetDecision::Inconclusive(_)) {
                return result;
            }
        }
        if let Some(joint) = joint {
            return match decide_exact_subset(joint, subset, budgets, search, &mut bb_nodes) {
                SubsetDecision::Feasible => SubsetDecision::Feasible,
                SubsetDecision::Infeasible(lo) => SubsetDecision::Infeasible(Proof::Joint(lo)),
                SubsetDecision::Inconclusive(cause) => SubsetDecision::Inconclusive(cause),
                SubsetDecision::BudgetExceeded(cause) => SubsetDecision::BudgetExceeded(cause),
            };
        }
        SubsetDecision::Inconclusive(None)
    });
    Some(record_cores(kernel, cores).outcome(kernel, params))
}

struct MarginalSubsets<'a, 'k> {
    kernel: &'k Kernel<'a>,
    runs: &'k [ObsRun],
    plan: &'a Plan<'a>,
    params: &'k Parameters,
    budgets: &'k Budgets,
    integrals: &'k IntegralMemo,
    factors: BTreeMap<usize, super::super::validated::Factor>,
    predictions: Vec<RowPredictionCache>,
    reuse: RefCell<PredictionReuse>,
    witnesses: Vec<Vec<Interval>>,
}

impl<'a, 'k> MarginalSubsets<'a, 'k> {
    fn new(
        kernel: &'k Kernel<'a>,
        runs: &'k [ObsRun],
        plan: &'a Plan<'a>,
        params: &'k Parameters,
        budgets: &'k Budgets,
        integrals: &'k IntegralMemo,
    ) -> Option<Self> {
        let mut factors = BTreeMap::new();
        for key in budgets.0.keys() {
            let [i] = key.as_deref()? else {
                return None;
            };
            let run = &runs[*i];
            if !run.prims.is_empty() {
                return None;
            }
            factors.insert(
                *i,
                super::super::validated::Factor::from_noise(kernel.memo, &run.noise, &run.selected)
                    .ok()?,
            );
        }
        let predictions = runs
            .iter()
            .enumerate()
            .map(|(i, run)| RowPredictionCache::new(kernel, run, i, params))
            .collect();
        Some(Self {
            kernel,
            runs,
            plan,
            params,
            budgets,
            integrals,
            factors,
            predictions,
            reuse: RefCell::default(),
            witnesses: params.witness.clone().into_iter().collect(),
        })
    }

    fn score(&mut self, subset: &[usize], values: &[Interval]) -> (bool, Option<Proof>) {
        match self.score_reusing(subset, values, prediction_reuse_enabled()) {
            Ok(score) => score,
            Err(Diverged) => self
                .score_reusing(subset, values, false)
                .unwrap_or((false, None)),
        }
    }

    fn score_reusing(
        &mut self,
        subset: &[usize],
        values: &[Interval],
        reuse: bool,
    ) -> Result<(bool, Option<Proof>), Diverged> {
        let mut ctx = self.kernel.comparison_context();
        ctx.use_graph_quadrature(self.integrals);
        ctx.set_globals(self.params.values(values).collect());
        let mut accepts = true;
        for &i in subset {
            let run = &self.runs[i];
            let cache = &mut self.predictions[i];
            let every_axis = cache.reads_every_axis(values);
            let (kernel, plan, params) = (self.kernel, self.plan, self.params);
            let mut evaluate =
                |ctx: &mut Ctx<'_>| cache.predictions(kernel, ctx, plan, run, params, values);
            let prediction = if reuse {
                self.reuse
                    .borrow_mut()
                    .predictions(&mut ctx, i, values, every_axis, evaluate)?
            } else {
                evaluate(&mut ctx)
            };
            let Ok(prediction) = prediction else {
                accepts = false;
                continue;
            };
            let Some(factor) = self.factors.get(&i) else {
                continue;
            };
            let residual = run
                .selected
                .iter()
                .zip(prediction)
                .map(|(&r, p)| run.vals[r].sub(&p))
                .collect();
            let Ok(gram) = factor.gram(&[residual]) else {
                accepts = false;
                continue;
            };
            let score = &gram[0][0];
            let budget = &self.budgets.0[&Some(vec![i])];
            // Zero is a common admissible nuisance assignment for a witness.
            // Exclusion also has to hold off that assignment.
            if run.shared.is_empty()
                && run.boxes.is_empty()
                && run.response_radii.is_empty()
                && budget.rejects(&score.lo)
            {
                return Ok((
                    false,
                    Some(Proof::Residual {
                        observation: i,
                        lower: score.lo.clone(),
                    }),
                ));
            }
            accepts &= budget.accepts(&score.hi);
        }
        Ok((accepts, None))
    }

    fn decide(&mut self, subset: &[usize], domain: &[Interval]) -> SubsetDecision<Proof> {
        if let Some(proof) = self.score(subset, domain).1 {
            return SubsetDecision::Infeasible(proof);
        }
        for i in (0..self.witnesses.len()).rev() {
            let point = self.witnesses[i].clone();
            if self.score(subset, &point).0 {
                return SubsetDecision::Feasible;
            }
        }

        let mut wide = self.params.clone();
        // A rejected submitted witness may lie outside the projected proposal box.
        wide.witness = None;
        let mut params = wide.clone();
        let mut restricted = true;
        for (bound, projected) in params.inner.iter_mut().zip(domain) {
            let lo = bound.lo.clone().max(projected.lo.clone());
            let hi = bound.hi.clone().min(projected.hi.clone());
            if lo > hi {
                restricted = false;
                break;
            }
            *bound = Interval::new(lo, hi);
        }
        if restricted {
            let midpoint = params
                .inner
                .iter()
                .map(|b| Interval::point(b.midpoint()))
                .collect::<Vec<_>>();
            if self.score(subset, &midpoint).0 {
                self.witnesses.push(midpoint);
                return SubsetDecision::Feasible;
            }
            if self.propose(subset, &params) {
                return SubsetDecision::Feasible;
            }
        }
        // The local proposal can converge from the full box where a tight projection stalls.
        if params.inner != wide.inner && self.propose(subset, &wide) {
            return SubsetDecision::Feasible;
        }
        SubsetDecision::Inconclusive(None)
    }

    fn propose(&mut self, subset: &[usize], params: &Parameters) -> bool {
        let active: Vec<_> = subset
            .iter()
            .copied()
            .filter(|i| self.factors.contains_key(i))
            .collect();
        let runs: Vec<_> = active.iter().map(|&i| self.runs[i].clone()).collect();
        let mut compare = self.kernel.cmp.clone();
        compare.observed = active
            .iter()
            .map(|&i| compare.observed[i].clone())
            .collect();
        let kernel = Kernel {
            inputs: self.kernel.inputs.clone(),
            cmp: &compare,
            bridge_id: self.kernel.bridge_id.clone(),
            measures: BTreeMap::new(),
            assumption_hitting_sets: None,
            ..*self.kernel
        };
        let budgets = Budgets(
            active
                .iter()
                .enumerate()
                .map(|(local, &i)| (Some(vec![local]), self.budgets.0[&Some(vec![i])].clone()))
                .collect(),
        );
        let search = |reuse| {
            proposal::search(
                &kernel,
                &runs,
                self.plan,
                params,
                &budgets,
                self.integrals,
                reuse,
            )
        };
        let point = search(prediction_reuse_enabled().then_some((&self.reuse, active.as_slice())))
            .or_else(|Diverged| search(None))
            .ok()
            .flatten();
        if let Some(point) = point
            && self.score(subset, &point).0
        {
            self.witnesses.push(point);
            return true;
        }
        false
    }
}
