use super::*;
use crate::linalg::Lower;
use num_traits::ToPrimitive;

/// Search a local linearization of the whitened rows. The caller checks every
/// proposed coordinate with the original role plan, covariance and response columns.
pub(super) fn point<'a>(
    kernel: &Kernel<'a>,
    runs: &[ObsRun],
    plan: &Plan<'a>,
    params: &Parameters,
    budgets: &Budgets,
    integrals: &IntegralMemo,
) -> Option<Vec<Interval>> {
    search(kernel, runs, plan, params, budgets, integrals, None)
        .ok()
        .flatten()
}

/// `point`, reusing the predictions of a pass in which `runs[k]` is the run `indices[k]`.
pub(super) fn search<'a>(
    kernel: &Kernel<'a>,
    runs: &[ObsRun],
    plan: &Plan<'a>,
    params: &Parameters,
    budgets: &Budgets,
    integrals: &IntegralMemo,
    reuse: Option<(&RefCell<PredictionReuse>, &[usize])>,
) -> Result<Option<Vec<Interval>>, Diverged> {
    let diverged = Cell::new(false);
    let point = search_point(
        kernel, runs, plan, params, budgets, integrals, reuse, &diverged,
    );
    if diverged.get() {
        Err(Diverged)
    } else {
        Ok(point)
    }
}

#[allow(clippy::too_many_arguments)]
fn search_point<'a>(
    kernel: &Kernel<'a>,
    runs: &[ObsRun],
    plan: &Plan<'a>,
    params: &Parameters,
    budgets: &Budgets,
    integrals: &IntegralMemo,
    reuse: Option<(&RefCell<PredictionReuse>, &[usize])>,
    diverged: &Cell<bool>,
) -> Option<Vec<Interval>> {
    let n = params.names.len();
    if n == 0 || n > 10 || runs.iter().map(|r| r.selected.len()).sum::<usize>() > 96 {
        return None;
    }
    let mut weights = Vec::new();
    for (i, r) in runs.iter().enumerate() {
        let budget = budgets
            .0
            .get(&Some(vec![i]))
            .or_else(|| (runs.len() == 1).then(|| budgets.0.get(&None)).flatten())?;
        let cutoff = budget.0.iter().map(|c| &c.value.lo).min()?.to_f64()?;
        if cutoff <= 0. {
            return None;
        }
        let matrix = covariance_block(&r.noise, &r.selected, &q_one()).ok()??;
        let m = r.selected.len();
        let vals = matrix
            .upper()
            .iter()
            .flatten()
            .map(|q| Some(q.to_f64()? * cutoff))
            .collect::<Option<Vec<_>>>()?;
        let lower = Lower::factor(&vals, m, m, 0.).ok()?.ok()?;
        weights.push(lower);
    }
    let coordinate = |x: &[f64]| {
        x.iter()
            .zip(&params.inner)
            .map(|(u, b)| {
                Some(Interval::point(
                    &b.lo + b.width() * Q::from_float(u.clamp(0., 1.))?,
                ))
            })
            .collect::<Option<Vec<_>>>()
    };
    let mut ctx = kernel.comparison_context();
    ctx.use_graph_quadrature(integrals);
    let mut caches: Vec<_> = runs
        .iter()
        .enumerate()
        .map(|(i, r)| RowPredictionCache::new(kernel, r, i, params))
        .collect();
    let mut residual = |x: &[f64]| {
        let at = coordinate(x)?;
        ctx.set_globals(params.values(&at).collect());
        ctx.forget_parameter_calls();
        let mut values = Vec::new();
        for (k, ((r, l), cache)) in runs.iter().zip(&weights).zip(&mut caches).enumerate() {
            let every_axis = cache.reads_every_axis(&at);
            let mut evaluate =
                |ctx: &mut Ctx<'_>| cache.predictions(kernel, ctx, plan, r, params, &at);
            let pred = match reuse {
                Some((reuse, indices)) => {
                    let reused = reuse
                        .borrow_mut()
                        .predictions(&mut ctx, indices[k], &at, every_axis, evaluate);
                    let Ok(pred) = reused else {
                        diverged.set(true);
                        return None;
                    };
                    pred
                }
                None => evaluate(&mut ctx),
            }
            .ok()?;
            let mut white = Vec::new();
            for (i, (&j, p)) in r.selected.iter().zip(pred).enumerate() {
                let raw = r.vals[j].sub(&p).iv().midpoint().to_f64()?;
                let partial: f64 = l
                    .row(i)
                    .iter()
                    .zip(&white)
                    .map(|(a, b): (&f64, &f64)| a * b)
                    .sum();
                white.push((raw - partial) / l.row(i)[i]);
            }
            values.extend(white);
        }
        Some(values)
    };
    let score = |values: &[f64]| {
        let mut offset = 0;
        let mut worst = 0_f64;
        let mut sum = 0.;
        for r in runs {
            let end = offset + r.selected.len();
            let chi: f64 = values[offset..end].iter().map(|v| v * v).sum();
            worst = worst.max(chi);
            sum += chi;
            offset = end;
        }
        (worst, worst + 0.01 * sum)
    };
    let mut x = vec![0.5; n];
    if let Some(w) = &params.witness {
        for ((v, i), b) in x.iter_mut().zip(w).zip(&params.inner) {
            if !b.is_point() {
                *v = ((i.midpoint() - &b.lo) / b.width()).to_f64()?;
            }
        }
    }
    let mut r = residual(&x)?;
    for _ in 0..5 {
        if score(&r).0 <= 1. {
            return coordinate(&x);
        }
        let mut deriv = Vec::new();
        for j in 0..n {
            let mut probe = x.clone();
            let h = if x[j] < 0.99 { 0.001 } else { -0.001 };
            probe[j] += h;
            deriv.push(
                residual(&probe)?
                    .iter()
                    .zip(&r)
                    .map(|(p, b)| (p - b) / h)
                    .collect::<Vec<_>>(),
            );
        }
        let mut linear = r.clone();
        let mut next = x.clone();
        for _ in 0..16 {
            let before = score(&linear).1;
            for (j, col) in deriv.iter().enumerate() {
                // The maximum of positive quadratic budgets is convex along a coordinate.
                let mut rows = linear.iter().zip(col);
                let parabolas: Vec<_> = runs
                    .iter()
                    .map(|r| {
                        rows.by_ref()
                            .take(r.selected.len())
                            .fold((0., 0., 0.), |(a, b, c), (v, w)| {
                                (a + w * w, b + 2. * v * w, c + v * v)
                            })
                    })
                    .collect();
                let objective = |d: f64| {
                    let (worst, sum) = parabolas
                        .iter()
                        .map(|(a, b, c)| (a * d + b) * d + c)
                        .fold((0_f64, 0.), |(m, s), v| (m.max(v), s + v));
                    worst + 0.01 * sum
                };
                let (mut lo, mut hi) = (-next[j], 1. - next[j]);
                for _ in 0..22 {
                    let a = (2. * lo + hi) / 3.;
                    let b = (lo + 2. * hi) / 3.;
                    if objective(a) <= objective(b) {
                        hi = b;
                    } else {
                        lo = a;
                    }
                }
                let step = (lo + hi) / 2.;
                if objective(step) < objective(0.) {
                    next[j] += step;
                    for (a, b) in linear.iter_mut().zip(col) {
                        *a += step * b;
                    }
                }
            }
            if before - score(&linear).1 < 1e-8 {
                break;
            }
        }
        let mut improved = false;
        for _ in 0..4 {
            let trial = residual(&next)?;
            if score(&trial).1 < score(&r).1 {
                x = next;
                r = trial;
                improved = true;
                break;
            }
            for (v, b) in next.iter_mut().zip(&x) {
                *v = (*v + b) / 2.;
            }
        }
        if !improved {
            break;
        }
    }
    coordinate(&x)
}
