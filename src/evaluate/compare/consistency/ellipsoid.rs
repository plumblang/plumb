use super::*;
use num_traits::ToPrimitive;

/// If r = b + Ax lies in r'C^-1r <= t, each row u of A^-1 gives
/// x_i in -u'b +/- sqrt(t u'Cu). Zero columns are unconstrained coordinates.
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
    let inverse = crate::evaluate::linalg::small::inverse(&matrix)?;
    active
        .iter()
        .zip(inverse)
        .map(|((axis, _), row)| {
            let u = row
                .into_iter()
                .map(|x| x.is_point().then_some(x.lo))
                .collect::<Option<Vec<_>>>()?;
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
            let radius = Interval::point(cutoff * variance).sqrt()?.hi;
            Some((
                *axis,
                Interval::new(centre.lo - &radius, centre.hi + radius),
            ))
        })
        .collect()
}

/// Twice the support minimum of u'r minus u'Cu is a lower bound for r'C^-1r.
/// Floating-point coordinate ascent proposes u. Only the exact dual inequality certifies.
fn dual_lower(cov: &Matrix, r: &[Interval]) -> Option<Q> {
    let floats = cov
        .iter()
        .map(|row| row.iter().map(Q::to_f64).collect::<Option<Vec<_>>>())
        .collect::<Option<Vec<_>>>()?;
    let bounds = r
        .iter()
        .map(|v| Some((v.lo.to_f64()?, v.hi.to_f64()?)))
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
    Some(
        u.iter()
            .zip(r)
            .zip(cov)
            .map(|((w, v), row)| {
                let edge = if w.is_negative() { &v.hi } else { &v.lo };
                w * (edge * q_int(2) - dot(row, &u))
            })
            .sum::<Q>()
            .max(q_zero()),
    )
}

#[derive(Clone)]
enum Proof {
    Residual { observation: usize, lower: Q },
    Disjoint { axis: usize },
    Joint(Q),
}

struct Projection<'a> {
    runs: &'a [ObsRun],
    budgets: &'a Budgets,
    coordinates: BTreeMap<usize, Vec<(usize, Interval)>>,
    covariances: BTreeMap<usize, CovSandwich>,
}

impl<'a> Projection<'a> {
    fn new(
        kernel: &Kernel<'_>,
        runs: &'a [ObsRun],
        plan: &Plan<'_>,
        params: &Parameters,
        budgets: &'a Budgets,
        integrals: &IntegralMemo,
    ) -> Self {
        let mut coordinates = BTreeMap::new();
        let mut covariances = BTreeMap::new();
        for (i, run) in runs.iter().enumerate() {
            if !run.shared.is_empty()
                || !run.boxes.is_empty()
                || !run.response_radii.is_empty()
                || !run.prims.is_empty()
                || run.selected.len() > 64
            {
                continue;
            }
            let Some(budget) = budgets.0.get(&Some(vec![i])) else {
                continue;
            };
            let Ok(Some(cov)) = covariance_block(&run.noise, &run.selected, &q_one()) else {
                continue;
            };
            covariances.insert(i, cov);
            if run.selected.len() <= 4
                && let Ok(joint) = Joint::assemble(
                    kernel.prog,
                    params.clone(),
                    std::slice::from_ref(run),
                    plan,
                    None,
                    integrals,
                )
                && let Some(cutoff) = budget.0.iter().map(|c| &c.value.hi).min()
                && let Some(bounds) = coordinate_bounds(&joint, cutoff)
            {
                coordinates.insert(i, bounds);
            }
        }
        Self {
            runs,
            budgets,
            coordinates,
            covariances,
        }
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
        ctx.globals = params.values(&domain).collect();
        for (&i, cov) in &self.covariances {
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
            if let Some(lower) = dual_lower(cov.upper(), &residual)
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
                    .insert("conditional.chi2.lo".into(), q_canonical(&lower));
                kernel
                    .measures
                    .insert("conditional.observed".into(), observed.clone());
                format!("{observed} exceeds its budget over the remaining parameter domain")
            }
            Self::Disjoint { axis } => {
                format!(
                    "the affine budget projections on {} are disjoint",
                    params.names[axis]
                )
            }
            Self::Joint(lower) => {
                kernel
                    .measures
                    .insert("core.chi2_min.lo".into(), q_canonical(&lower));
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
#[allow(clippy::too_many_arguments)]
pub(super) fn conflict<'a>(
    kernel: &mut Kernel<'a>,
    runs: &[ObsRun],
    plan: &'a Plan<'a>,
    params: &Parameters,
    budgets: &Budgets,
    seed: Seed<'_, '_>,
    integrals: &IntegralMemo,
    search: &SearchBudget,
) -> Option<Outcome> {
    let projection = Projection::new(kernel, runs, plan, params, budgets, integrals);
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
            witnesses: params.witness.clone().into_iter().collect(),
        })
    }

    fn score(&mut self, subset: &[usize], values: &[Interval]) -> (bool, Option<Proof>) {
        let mut ctx = self.kernel.comparison_context();
        ctx.use_graph_quadrature(self.integrals);
        ctx.globals = self.params.values(values).collect();
        let mut accepts = true;
        for &i in subset {
            let run = &self.runs[i];
            let Ok(prediction) = self.predictions[i].predictions(
                self.kernel,
                &mut ctx,
                self.plan,
                run,
                self.params,
                values,
            ) else {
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
                return (
                    false,
                    Some(Proof::Residual {
                        observation: i,
                        lower: score.lo.clone(),
                    }),
                );
            }
            accepts &= budget.accepts(&score.hi);
        }
        (accepts, None)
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

        let mut params = self.params.clone();
        // A rejected submitted witness may lie outside the projected proposal box.
        params.witness = None;
        for (bound, restricted) in params.inner.iter_mut().zip(domain) {
            let lo = bound.lo.clone().max(restricted.lo.clone());
            let hi = bound.hi.clone().min(restricted.hi.clone());
            if lo > hi {
                return SubsetDecision::Inconclusive(None);
            }
            *bound = Interval::new(lo, hi);
        }
        let midpoint = params
            .inner
            .iter()
            .map(|b| Interval::point(midpoint(b)))
            .collect::<Vec<_>>();
        if self.score(subset, &midpoint).0 {
            self.witnesses.push(midpoint);
            return SubsetDecision::Feasible;
        }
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
        if let Some(point) =
            proposal::point(&kernel, &runs, self.plan, &params, &budgets, self.integrals)
            && self.score(subset, &point).0
        {
            self.witnesses.push(point);
            return SubsetDecision::Feasible;
        }
        SubsetDecision::Inconclusive(None)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn residual_box_dual_separates_only_disjoint_ellipsoids() {
        let c = vec![vec![q_int(2), q_one()], vec![q_one(), q_int(2)]];
        let separated = [
            Interval::new(q_int(3), q_int(4)),
            Interval::new(q_int(3), q_int(4)),
        ];
        let lo = dual_lower(&c, &separated).unwrap();
        assert!(lo > q_int(5) && lo <= q_int(6));
        let touching = [
            Interval::new(q_zero(), q_int(4)),
            Interval::new(q_zero(), q_int(4)),
        ];
        assert_eq!(dual_lower(&c, &touching), Some(q_zero()));
    }
}
