use super::*;

#[derive(Default)]
pub(super) struct Responses {
    pub columns: BTreeMap<String, Vec<Real>>,
    pub bounded: BTreeSet<String>,
}

impl Responses {
    pub fn collect(runs: &[ObsRun]) -> Run<Self> {
        let bounded: BTreeSet<_> = runs
            .iter()
            .flat_map(|r| r.boxes.iter().map(|b| b.key.clone()))
            .collect();
        let keys: BTreeSet<_> = runs
            .iter()
            .flat_map(|r| r.shared.iter().map(|(k, _)| k))
            .cloned()
            .chain(bounded.iter().cloned())
            .collect();
        let mut columns = BTreeMap::new();
        for key in keys {
            let mut col = Vec::new();
            for r in runs {
                col.extend(response(r, &key, bounded.contains(&key))?);
            }
            columns.insert(key, col);
        }
        Ok(Self { columns, bounded })
    }
}

pub(super) fn response(r: &ObsRun, key: &str, bounded: bool) -> Run<Vec<Real>> {
    let mut col = vec![q_zero(); r.selected.len()];
    if bounded {
        for term in r.boxes.iter().filter(|t| t.key == key) {
            let width = term.bound.as_ref().ok_or_else(|| {
                Halt::Unresolved("unbounded systematic has no finite response".into())
            })?;
            for (a, &i) in col.iter_mut().zip(&r.selected) {
                *a += &term.weights[i] * width;
            }
        }
    } else {
        for (_, w) in r.shared.iter().filter(|(k, _)| k == key) {
            for (a, &i) in col.iter_mut().zip(&r.selected) {
                *a += &w[i];
            }
        }
    }
    let rad = r.response_radii.get(key);
    Ok(col
        .into_iter()
        .zip(&r.selected)
        .map(|(v, &i)| match rad {
            Some(rad) => Real::from_interval(Interval::new(&v - &rad[i], v + &rad[i])),
            None => Real::Exact(v),
        })
        .collect())
}

pub(super) fn constrained_error(sym: &str) -> Halt {
    Halt::Blocked(
        RefusalReason::UnknownDatasetDependence,
        Some(sym.to_owned()),
        format!(
            "upstream fit residuals constrain systematic `{sym}`, so the factor cannot certify the full likelihood. Use a view that retains the dependence on `{sym}`, or fit the original observations jointly"
        ),
    )
}
pub(super) fn gate<'a>(runs: impl IntoIterator<Item = &'a ObsRun>) -> Run<()> {
    let runs: Vec<_> = runs.into_iter().collect();
    for (i, run) in runs.iter().enumerate() {
        for sym in &run.residual_constrained {
            if runs.iter().enumerate().any(|(j, other)| {
                i != j
                    && (other.shared.iter().any(|(k, _)| k == sym)
                        || other.boxes.iter().any(|b| &b.key == sym)
                        || other.residual_constrained.contains(sym))
            }) {
                return Err(constrained_error(sym));
            }
        }
    }
    Ok(())
}

// Accept only an exact identity on every selected row. A failed certificate
// preserves the residual constraint even if the numerical residual is tiny.
pub(super) fn component(x: &[Vec<Q>], a: &[Real], estimate: &[Interval]) -> Option<Vec<Q>> {
    let a: Vec<&Q> = a.iter().map(Real::exact).collect::<Option<_>>()?;
    let verify = |c: &[Q]| {
        (0..a.len()).all(|i| {
            x.iter()
                .zip(c)
                .filter(|(r, v)| !v.is_zero() && !r[i].is_zero())
                .map(|(r, v)| &r[i] * v)
                .sum::<Q>()
                == *a[i]
        })
    };
    let mid: Vec<_> = estimate
        .iter()
        .map(|v| (&v.lo + &v.hi) / q_int(2))
        .collect();
    if verify(&mid) {
        return Some(mid);
    }
    let rounded: Vec<_> = mid.iter().map(Q::round).collect();
    if verify(&rounded) {
        return Some(rounded);
    }
    let p = x.len();
    let mut pivots: BTreeMap<usize, Vec<Q>> = BTreeMap::new();
    for (i, target) in a.iter().enumerate() {
        let mut row = x
            .iter()
            .map(|col| col[i].clone())
            .chain(std::iter::once((*target).clone()))
            .collect::<Vec<_>>();
        for (&j, base) in &pivots {
            let v = row[j].clone();
            if !v.is_zero() {
                for (s, b) in row[j..].iter_mut().zip(&base[j..]) {
                    *s -= &v * b;
                }
            }
        }
        if let Some(j) = row[..p].iter().position(|v| !v.is_zero()) {
            let d = row[j].clone();
            for v in &mut row[j..] {
                *v /= &d;
            }
            pivots.insert(j, row);
            if pivots.len() == p {
                break;
            }
        } else if !row[p].is_zero() {
            return None;
        }
    }
    let mut c = vec![q_zero(); p];
    for (j, row) in pivots.iter().rev() {
        c[*j] = &row[p] - dot(&row[j + 1..p], &c[j + 1..]);
    }
    verify(&c).then_some(c)
}
