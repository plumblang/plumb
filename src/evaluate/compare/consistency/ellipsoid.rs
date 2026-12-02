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

// Each cut used here is on a single marginal covariance. Once the full joint
// covariance is validated, cross-block entries do not enter those cuts.
pub(super) fn conflict(
    kernel: &mut Kernel<'_>,
    runs: &[ObsRun],
    plan: &Plan<'_>,
    params: &Parameters,
    budgets: &Budgets,
    integrals: &IntegralMemo,
) -> Option<Outcome> {
    let eligible = runs
        .iter()
        .enumerate()
        .filter_map(|(i, r)| {
            if !r.shared.is_empty()
                || !r.boxes.is_empty()
                || !r.response_radii.is_empty()
                || !r.prims.is_empty()
            {
                return None;
            }
            Some((r, budgets.0.get(&Some(vec![i]))?))
        })
        .collect::<Vec<_>>();
    let mut domain = params.outer.clone();
    let mut sources = BTreeSet::new();
    for &(run, budget) in &eligible {
        if run.selected.len() > 4 {
            continue;
        }
        let Ok(joint) = Joint::assemble(
            kernel.prog,
            params.clone(),
            std::slice::from_ref(run),
            plan,
            None,
            integrals,
        ) else {
            continue;
        };
        let cutoff = budget.0.iter().map(|c| &c.value.hi).min()?;
        let Some(bounds) = coordinate_bounds(&joint, cutoff) else {
            continue;
        };
        for (i, bound) in bounds {
            let lo = domain[i].lo.clone().max(bound.lo);
            let hi = domain[i].hi.clone().min(bound.hi);
            if lo > hi {
                return None;
            }
            if lo != domain[i].lo || hi != domain[i].hi {
                domain[i] = Interval::new(lo, hi);
                sources.insert(run.name.as_str());
            }
        }
    }
    if sources.is_empty() {
        return None;
    }
    let mut ctx = kernel.comparison_context();
    ctx.use_graph_quadrature(integrals);
    ctx.globals = params.values(&domain).collect();
    for (run, budget) in eligible {
        if sources.contains(run.name.as_str()) || run.selected.len() > 64 {
            continue;
        }
        let Ok(Some(cov)) = covariance_block(&run.noise, &run.selected, &q_one()) else {
            continue;
        };
        let Ok(pred) = kernel.plan_predictions(&ctx, run, plan) else {
            continue;
        };
        let r: Vec<_> = run
            .selected
            .iter()
            .zip(pred)
            .map(|(&i, p)| run.vals[i].sub(&p).iv())
            .collect();
        if let Some(lower) = dual_lower(cov.upper(), &r)
            && budget.rejects(&lower)
        {
            sources.insert(&run.name);
            let names = sources.into_iter().collect::<Vec<_>>().join(",");
            kernel
                .measures
                .insert("conflict_core".into(), names.clone());
            kernel
                .measures
                .insert("conflict_core.minimal".into(), "unproved".into());
            kernel
                .measures
                .insert("conflict_cores.complete".into(), "false".into());
            kernel
                .measures
                .insert("conditional.chi2.lo".into(), q_canonical(&lower));
            kernel
                .measures
                .insert("conditional.observed".into(), run.name.clone());
            return Some(Outcome::Conflict {
                kind: ConflictKind::CertifiedEnclosure,
                method: EvidenceMethod::StatisticalComparison,
                witness: format!(
                    "the affine budget projections in [{names}] force {} above its budget",
                    run.name
                ),
            });
        }
    }
    None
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
