use super::*;
use crate::domain::data::DenseArtifact;
use crate::evaluate::linalg::{CertError, EXACT_LDLT_MAX_N, SpdCertificate, small};

impl From<CertError> for Halt {
    fn from(value: CertError) -> Self {
        match value {
            CertError::Loose(s) => Halt::Unresolved(s),
            CertError::NonPositive(s) | CertError::Asymmetric(s) | CertError::Indefinite(s) => {
                Halt::Blocked(RefusalReason::NonPositiveDefiniteCovariance, None, s)
            }
        }
    }
}

pub(super) enum NoiseFactorError {
    Definitive(Halt),
    Diagnostic(Halt),
}
pub(super) fn needed(runs: &[ObsRun]) -> bool {
    runs.iter().any(|r| {
        r.validated_noise
            || matches!(&r.noise, Noise::Absent if r.selected.len() > EXACT_LDLT_MAX_N)
            || matches!(&r.noise, Noise::Dense(..))
            || matches!(&r.noise,Noise::Sigma(s) if s.len()>EXACT_LDLT_MAX_N)
            || matches!(&r.noise,Noise::Cov(c,_) if c.lo.len()>EXACT_LDLT_MAX_N)
    })
}
fn loose() -> Halt {
    Halt::Unresolved("covariance or residual exceeds certified binary64 range".into())
}
fn midpoint(v: &Interval) -> Q {
    (&v.lo + &v.hi) / q_int(2)
}
fn radius(v: &Interval) -> Q {
    (&v.hi - &v.lo) / q_int(2)
}

fn floats(c: &Matrix) -> Run<DenseArtifact> {
    let n = c.len();
    if c.iter().any(|r| r.len() != n) {
        return Err(loose());
    }
    let mut data = Vec::with_capacity(n * n);
    let mut exact = true;
    for (i, row) in c.iter().enumerate() {
        for (j, q) in row.iter().enumerate() {
            if q != &c[j][i] {
                return Err(Halt::Blocked(
                    RefusalReason::NonPositiveDefiniteCovariance,
                    None,
                    format!("asymmetric at ({i}, {j})"),
                ));
            }
            let v = q.to_f64().ok_or_else(loose)?;
            let dyadic = Q::from_float(v).ok_or_else(loose)?;
            if &dyadic != q {
                if !v.is_normal() || (q - &dyadic).abs() > dyadic.abs() / q_int(1i128 << 53) {
                    return Err(loose());
                }
                exact = false;
            }
            data.push(v);
        }
    }
    Ok(DenseArtifact {
        shape: vec![n, n],
        data: data.into(),
        exact,
    })
}

pub(super) enum Factor {
    Sandwich(Box<Factor>, Box<Factor>),
    Dense(std::sync::Arc<SpdCertificate>),
    Exact(Ldlt),
    Diagonal(Vec<Real>),
}
impl Factor {
    fn dense_raw(
        memo: &CertificateSession,
        data: &DenseArtifact,
        sel: &[usize],
        fits_sha: Option<&str>,
    ) -> Result<Self, CertError> {
        let n = data.shape[0];
        let full = memo.certify(data, fits_sha, &(0..n).collect::<Vec<_>>(), data)?;
        if sel.iter().copied().eq(0..n) {
            return Ok(Self::Dense(full));
        }
        drop(full);
        let selected = DenseArtifact {
            shape: vec![sel.len(); 2],
            data: sel
                .iter()
                .flat_map(|&i| sel.iter().map(move |&j| data.data[i * n + j]))
                .collect(),
            exact: data.exact,
        };
        Ok(Self::Dense(memo.certify(data, fits_sha, sel, &selected)?))
    }
    fn dense(
        memo: &CertificateSession,
        data: &DenseArtifact,
        sel: &[usize],
        fits_sha: Option<&str>,
    ) -> Run<Self> {
        Self::dense_raw(memo, data, sel, fits_sha).map_err(Into::into)
    }
    pub(super) fn from_noise_classified(
        memo: &CertificateSession,
        noise: &Noise,
        sel: &[usize],
    ) -> Result<Self, NoiseFactorError> {
        let map_cert = |err: CertError| match err {
            CertError::Asymmetric(_) | CertError::Indefinite(_) => {
                NoiseFactorError::Definitive(err.into())
            }
            CertError::NonPositive(_) | CertError::Loose(_) => {
                NoiseFactorError::Diagnostic(err.into())
            }
        };
        match noise {
            Noise::Dense(d, sha) => {
                Self::dense_raw(memo, d, sel, d.exact.then_some(sha.as_str())).map_err(map_cert)
            }
            Noise::Cov(c, _) if c.hi.is_none() && c.lo.len() > EXACT_LDLT_MAX_N => {
                let is_asymmetric = c.lo.iter().enumerate().any(|(i, row)| {
                    row.iter()
                        .enumerate()
                        .any(|(j, q)| c.lo.get(j).and_then(|r| r.get(i)) != Some(q))
                });
                let dense = floats(&c.lo).map_err(|err| {
                    if is_asymmetric {
                        NoiseFactorError::Definitive(err)
                    } else {
                        NoiseFactorError::Diagnostic(err)
                    }
                })?;
                Self::dense_raw(memo, &dense, sel, None).map_err(map_cert)
            }
            Noise::Cov(c, _) if c.hi.is_none() => {
                if c.lo.iter().enumerate().any(|(i, row)| {
                    row.iter()
                        .enumerate()
                        .any(|(j, q)| c.lo.get(j).and_then(|r| r.get(i)) != Some(q))
                }) {
                    return Err(NoiseFactorError::Definitive(Halt::Blocked(
                        RefusalReason::NonPositiveDefiniteCovariance,
                        None,
                        "asymmetric covariance".into(),
                    )));
                }
                Self::from_noise(memo, noise, sel).map_err(NoiseFactorError::Diagnostic)
            }
            _ => Self::from_noise(memo, noise, sel).map_err(NoiseFactorError::Diagnostic),
        }
    }
    pub(super) fn joint(memo: &CertificateSession, noise: &Noise, sel: &[usize]) -> Run<Self> {
        Self::from_noise(memo, noise, sel).map_err(|err| match err {
            Halt::Unresolved(detail) => {
                Halt::Blocked(RefusalReason::NonPositiveDefiniteCovariance, None, detail)
            }
            other => other,
        })
    }
    pub(super) fn from_noise(memo: &CertificateSession, noise: &Noise, sel: &[usize]) -> Run<Self> {
        match noise {
            Noise::Dense(d, sha) => Self::dense(memo, d, sel, d.exact.then_some(sha.as_str())),
            Noise::Cov(c, _) if c.hi.is_none() => {
                if c.lo.len() > EXACT_LDLT_MAX_N {
                    return Self::dense(memo, &floats(&c.lo)?, sel, None);
                }
                let factor = |m: &Matrix| {
                    ldlt_factor(m)
                        .map(|(l, d)| Self::Exact(Ldlt { l, d }))
                        .ok_or_else(|| {
                            Halt::Blocked(
                                RefusalReason::NonPositiveDefiniteCovariance,
                                None,
                                "invalid primitive covariance".into(),
                            )
                        })
                };
                let full = factor(&c.lo)?;
                if sel.iter().copied().eq(0..c.lo.len()) {
                    Ok(full)
                } else {
                    factor(
                        &sel.iter()
                            .map(|&i| sel.iter().map(|&j| c.lo[i][j].clone()).collect())
                            .collect(),
                    )
                }
            }
            Noise::Cov(c, _) => {
                let endpoint = |m: &Matrix| {
                    Self::from_noise(
                        memo,
                        &Noise::Cov(CovSandwich::exact(m.clone()), String::new()),
                        sel,
                    )
                    .map_err(|_| {
                        Halt::Unresolved("covariance endpoint lacks a positive floor".into())
                    })
                };
                Ok(Self::Sandwich(
                    Box::new(endpoint(&c.lo)?),
                    Box::new(endpoint(c.upper())?),
                ))
            }
            Noise::Sigma(s) => {
                if s.iter().any(|v| !v.lo().is_positive()) {
                    return Err(Halt::Blocked(
                        RefusalReason::NonPositiveDefiniteCovariance,
                        None,
                        "nonpositive Gaussian sigma".into(),
                    ));
                }
                Ok(Self::Diagonal(sel.iter().map(|&i| s[i].clone()).collect()))
            }
            _ => Err(Halt::Unresolved(
                "cannot certify this primitive covariance enclosure".into(),
            )),
        }
    }
    fn from_projected_noise(
        memo: &CertificateSession,
        run: &ObsRun,
        columns: &[Vec<Q>],
    ) -> Run<Self> {
        let rows = run.selected.len();
        let projected = covariance_block(&run.noise, &run.selected, &q_one())?;
        if projected.is_none() && columns.len() < rows {
            return Err(Halt::Blocked(
                RefusalReason::NonPositiveDefiniteCovariance,
                None,
                "too few independent Gaussian directions for the selected rows".into(),
            ));
        }
        let mut covariance = projected.unwrap_or_else(|| CovSandwich::zeros(rows));
        for col in columns {
            covariance.add_outer(col);
        }
        Self::from_noise(
            memo,
            &Noise::Cov(covariance, String::new()),
            &(0..rows).collect::<Vec<_>>(),
        )
    }

    pub(super) fn floor_shift(&self) -> Option<(Q, Q)> {
        match self {
            Self::Dense(c) => Some((Q::from_float(c.floor())?, Q::from_float(c.sigma())?)),
            Self::Diagonal(s) => Some((s.iter().map(|x| x.iv().sq().lo).min()?, q_zero())),
            Self::Sandwich(lo, _) => lo.floor_shift(),
            Self::Exact(f) => {
                // Bound both induced norms of L^{-1} by triangular substitution
                // in |L-I|. Their product bounds the squared spectral norm.
                let n = f.d.len();
                let mut rows = vec![q_one(); n];
                let mut cols = rows.clone();
                for i in 0..n {
                    let sum = f.l[i][..i]
                        .iter()
                        .zip(&rows[..i])
                        .map(|(a, b)| a.abs() * b)
                        .sum::<Q>();
                    rows[i] += sum;
                }
                for i in (0..n).rev() {
                    let sum = (i + 1..n).map(|j| f.l[j][i].abs() * &cols[j]).sum::<Q>();
                    cols[i] += sum;
                }
                Some((
                    f.d.iter().min()? / (rows.into_iter().max()? * cols.into_iter().max()?),
                    q_zero(),
                ))
            }
        }
    }
    pub(super) fn gram(&self, cols: &[Vec<Real>]) -> Run<Vec<Vec<Interval>>> {
        if let Self::Sandwich(smaller, larger) = self {
            let upper = smaller.gram(cols)?;
            let lower = larger.gram(cols)?;
            let delta: Vec<_> = upper
                .iter()
                .zip(&lower)
                .enumerate()
                .map(|(i, (u, l))| (&u[i].hi - &l[i].lo).max(q_zero()))
                .collect();
            return Ok(lower
                .iter()
                .enumerate()
                .map(|(i, row)| {
                    row.iter()
                        .enumerate()
                        .map(|(j, v)| {
                            if i == j {
                                Interval::new(v.lo.clone(), upper[i][i].hi.clone())
                            } else {
                                let w = Interval::point(&delta[i] * &delta[j])
                                    .sqrt()
                                    .expect("nonnegative radius")
                                    .hi;
                                v.add(&Interval::new(-&w, w))
                            }
                        })
                        .collect()
                })
                .collect());
        }
        if let Self::Dense(c) = self {
            let mut x = Vec::new();
            let mut radii = Vec::new();
            for col in cols {
                if col.len() != c.scales().len() {
                    return Err(loose());
                }
                let mut mid = Vec::new();
                let mut rad = Vec::new();
                for (value, &scale) in col.iter().zip(c.scales()) {
                    if let Some(q) = value.exact()
                        && (q.is_zero() || q.is_one())
                    {
                        mid.push(if q.is_zero() { 0. } else { scale });
                        rad.push(0.);
                        continue;
                    }
                    // Power-of-two scaling of a binary64-exact dyadic is exact
                    // while both the input and result remain normal.
                    if let Some(q) = value.exact()
                        && q.denom().trailing_zeros() == Some(q.denom().bits() - 1)
                        && q.numer().bits() - q.numer().trailing_zeros().unwrap_or(0) <= 53
                        && let Some(x) = q.to_f64()
                        && x.is_normal()
                        && (x * scale).is_normal()
                    {
                        mid.push(x * scale);
                        rad.push(0.);
                        continue;
                    }
                    let v = value.iv();
                    let s = Q::from_float(scale).ok_or_else(loose)?;
                    let m = (midpoint(&v) * &s).to_f64().ok_or_else(loose)?;
                    let center = Q::from_float(m).ok_or_else(loose)?;
                    let r = (center.clone() - v.lo * &s).max(v.hi * s - center);
                    let rf = if r.is_zero() {
                        0.
                    } else {
                        r.to_f64().ok_or_else(loose)?.next_up()
                    };
                    mid.push(m);
                    rad.push(rf);
                }
                x.push(mid);
                radii.push(rad);
            }
            return Ok(c.gram_scaled(&x, &radii)?);
        }
        Ok(cols
            .iter()
            .map(|a| {
                cols.iter()
                    .map(|b| match self {
                        Self::Exact(f) => f.bilin(a, b).iv(),
                        Self::Diagonal(s) => a.iter().zip(b).zip(s).fold(
                            Interval::from_int(0),
                            |sum, ((a, b), s)| {
                                sum.add(
                                    &a.iv()
                                        .mul(&b.iv())
                                        .div(&s.iv().sq())
                                        .expect("positive sigma"),
                                )
                            },
                        ),
                        _ => unreachable!(),
                    })
                    .collect()
            })
            .collect())
    }
}

fn certify_primitive_noise(memo: &CertificateSession, run: &ObsRun) -> Run<()> {
    if run.prims.is_empty() {
        if !matches!(run.noise, Noise::Absent) {
            Factor::from_noise(memo, &run.noise, &(0..run.vals.len()).collect::<Vec<_>>())?;
        }
    } else {
        for p in run.prims.values() {
            Factor::from_noise(
                memo,
                &Noise::Cov(p.cov.clone(), String::new()),
                &(0..p.cov.lo.len()).collect::<Vec<_>>(),
            )?;
        }
    }
    Ok(())
}

pub(super) fn marginalized(g: &[Vec<Interval>], k: usize) -> Run<Vec<Vec<Interval>>> {
    let m = g.len() - k;
    let mut out: Vec<Vec<Interval>> = g[..m].iter().map(|r| r[..m].to_vec()).collect();
    if k == 0 {
        return Ok(out);
    }
    let mut precision: Vec<_> = g[m..].iter().map(|r| r[m..].to_vec()).collect();
    for (i, r) in precision.iter_mut().enumerate() {
        r[i] = r[i].add(&Interval::from_int(1));
    }
    let inv = small::inverse(&precision).ok_or_else(|| {
        Halt::Unresolved("shared nuisance precision enclosure is too wide".into())
    })?;
    for (i, row) in out.iter_mut().enumerate() {
        let tmp: Vec<_> = (0..k)
            .map(|j| {
                inv.iter()
                    .zip(&g[i][m..])
                    .fold(Interval::from_int(0), |a, (r, v)| a.add(&r[j].mul(v)))
            })
            .collect();
        for (j, v) in row.iter_mut().enumerate() {
            let corr = tmp
                .iter()
                .zip(&g[j][m..])
                .fold(Interval::from_int(0), |s, (a, b)| s.add(&a.mul(b)));
            *v = v.sub(&corr);
        }
    }
    for i in 0..m {
        let (previous, current) = out.split_at_mut(i);
        for (j, row) in previous.iter_mut().enumerate() {
            let a = &mut current[0][j];
            let b = &mut row[i];
            let lo = a.lo.clone().max(b.lo.clone());
            let hi = a.hi.clone().min(b.hi.clone());
            if lo > hi {
                return Err(loose());
            }
            *a = Interval::new(lo, hi);
            *b = a.clone();
        }
    }
    Ok(out)
}

// A convex quadratic attains its box minimum on a face. A singular free Hessian
// has a flat direction to a smaller face, so invertible free blocks and vertices suffice.
fn box_minimizer(h: &Matrix, b: &[Q]) -> Option<Vec<Q>> {
    let n = b.len();
    let mut preferred = vec![q_zero(); n];
    for i in 0..n {
        if h[i][i].is_positive() {
            preferred[i] = (-(&b[i] + dot(&h[i], &preferred)) / &h[i][i]).clamp(-q_one(), q_one());
        }
    }
    let optimal = |x: &[Q]| {
        h.iter().zip(b).zip(x).all(|((row, b), v)| {
            let slope = b + dot(row, x);
            slope.is_zero()
                || (v == &q_one() && slope.is_negative())
                || (v == &-q_one() && slope.is_positive())
        })
    };
    if optimal(&preferred) {
        return Some(preferred);
    }
    let choices: Vec<_> = preferred
        .iter()
        .map(|v| {
            if v == &q_one() {
                [1, 0, -1]
            } else if v == &-q_one() {
                [-1, 0, 1]
            } else {
                [0, -1, 1]
            }
        })
        .collect();
    for mut face in 0..3usize.pow(n as u32) {
        let mut x = Vec::with_capacity(n);
        let mut free = Vec::new();
        for (i, order) in choices.iter().enumerate() {
            let state = order[face % 3];
            face /= 3;
            x.push(q_int(state));
            if state == 0 {
                free.push(i);
            }
        }
        if !free.is_empty() {
            let sub: Matrix = free
                .iter()
                .map(|&i| free.iter().map(|&j| h[i][j].clone()).collect())
                .collect();
            let Some((l, d)) = ldlt_factor(&sub) else {
                continue;
            };
            let mut y: Vec<Q> = Vec::with_capacity(free.len());
            for (k, &i) in free.iter().enumerate() {
                y.push(-(&b[i] + dot(&h[i], &x)) - dot(&l[k][..k], &y));
            }
            for k in (0..free.len()).rev() {
                x[free[k]] = &y[k] / &d[k]
                    - (k + 1..free.len())
                        .map(|j| &l[j][k] * &x[free[j]])
                        .sum::<Q>();
            }
        }
        if x.iter().any(|v| v.abs() > q_one()) {
            continue;
        }
        if optimal(&x) {
            return Some(x);
        }
    }
    None
}

pub(super) struct BoxExtrema {
    pub(super) min: Interval,
    pub(super) max: Interval,
}

// Box columns already contain the half-width. The midpoint polynomial is in coordinates [-1,1].
pub(super) fn box_range(g: &[Vec<Interval>]) -> Run<Interval> {
    let bounds = box_extrema(g, None)?;
    Ok(Interval::new(bounds.min.lo, bounds.max.hi))
}

pub(super) fn box_extrema(g: &[Vec<Interval>], inner: Option<&[Q]>) -> Run<BoxExtrema> {
    let n = g.len() - 1;
    if n == 0 {
        let score = Interval::new(
            g[0][0].lo.clone().max(q_zero()),
            g[0][0].hi.clone().max(q_zero()),
        );
        return Ok(BoxExtrema {
            min: score.clone(),
            max: score,
        });
    }
    let mut h: Matrix = g[1..]
        .iter()
        .map(|r| r[1..].iter().map(midpoint).collect())
        .collect();
    let b: Vec<Q> = g[0][1..].iter().map(midpoint).collect();
    let c = midpoint(&g[0][0]);
    let mut slack: Q = g.iter().flatten().map(radius).sum();
    if ldlt_factor(&h).is_none() {
        let tau = g[1..]
            .iter()
            .map(|r| r[1..].iter().map(radius).sum::<Q>())
            .max()
            .unwrap_or_else(q_zero);
        for (i, r) in h.iter_mut().enumerate() {
            r[i] += &tau;
        }
        slack += tau * q_int(n as i128);
    }
    let value = |x: &[Q]| {
        &c + q_int(2) * dot(&b, x) + h.iter().zip(x).map(|(row, v)| dot(row, x) * v).sum::<Q>()
    };
    let vertex = |mask: usize| -> Vec<Q> {
        (0..n)
            .map(|i| q_int(if mask >> i & 1 == 0 { -1 } else { 1 }))
            .collect()
    };
    let (hi, mask) = (0..1usize << n)
        .map(|mask| (value(&vertex(mask)), mask))
        .max()
        .unwrap();
    let x = box_minimizer(&h, &b)
        .ok_or_else(|| Halt::Unresolved("cannot certify the midpoint box minimum".into()))?;
    let lo = value(&x);
    // Endpoints of an open or numerically enclosed box may be inadmissible.
    // Re-evaluate both candidate shifts inside a guaranteed closed sub-box.
    let (near, far) = if let Some(fractions) = inner {
        let inside = |x: &[Q]| {
            value(
                &x.iter()
                    .zip(fractions)
                    .map(|(v, f)| v.clone().clamp(-f, f.clone()))
                    .collect::<Vec<_>>(),
            )
        };
        (inside(&x), inside(&vertex(mask)))
    } else {
        (lo.clone(), hi.clone())
    };
    Ok(BoxExtrema {
        min: Interval::new((lo - &slack).max(q_zero()), near + &slack),
        max: Interval::new((far - &slack).max(q_zero()), hi + &slack),
    })
}

pub(super) struct Blocks {
    groups: Vec<Vec<usize>>,
    factors: Vec<Factor>,
    responses: Vec<Vec<Vec<Real>>>,
    normals: usize,
    width: usize,
}
impl Blocks {
    pub(super) fn prepare(
        memo: &CertificateSession,
        runs: &[ObsRun],
        joint: Option<CovSandwich>,
        subsets: impl Iterator<Item = Vec<usize>>,
    ) -> Run<Self> {
        let boxes: BTreeSet<_> = runs
            .iter()
            .flat_map(|r| r.boxes.iter().map(|b| &b.key))
            .collect();
        let mut local = local_gaussian_sources(runs);
        local.retain(|key| {
            joint.is_none() && !runs.iter().any(|r| r.response_radii.contains_key(*key))
        });
        let normals: BTreeSet<_> = runs
            .iter()
            .flat_map(|r| r.shared.iter().map(|(key, _)| key))
            .filter(|key| !local.contains(key))
            .collect();
        if boxes.len() > MAX_BOX_DIMENSIONS {
            return Err(Halt::Unresolved("too many bounded systematics".into()));
        }
        let mut factors = Vec::new();
        let mut responses = Vec::new();
        for r in runs {
            if r.selected.is_empty() {
                return Err(Halt::Unresolved("empty covariance block".into()));
            }
            require_uncertainty(&r.unspecified_uncertainty)?;
            if !r.prims.is_empty() {
                certify_primitive_noise(memo, r)?;
            }
            let mut shared = BTreeMap::new();
            for (key, w) in &r.shared {
                let col = shared
                    .entry(key)
                    .or_insert_with(|| vec![q_zero(); r.selected.len()]);
                for (a, &i) in col.iter_mut().zip(&r.selected) {
                    *a += &w[i];
                }
            }
            let factor = if matches!(r.noise, Noise::Absent) || !r.prims.is_empty() {
                // Exclusive nuisances supply a block covariance. Cross-block nuisances must
                // stay in the joint solve so they retain the same realization in all blocks.
                let columns: Vec<_> = local.iter().filter_map(|k| shared.remove(k)).collect();
                match Factor::from_projected_noise(memo, r, &columns) {
                    Err(Halt::Blocked(RefusalReason::NonPositiveDefiniteCovariance, ..))
                        if shared.values().flatten().any(|w| !w.is_zero()) =>
                    {
                        return Err(Halt::Unresolved(
                            "the local covariance floor cannot be separated from cross-block Gaussian nuisances".into()
                        ));
                    }
                    other => other?,
                }
            } else {
                Factor::from_noise(memo, &r.noise, &r.selected)?
            };
            factors.push(factor);
            let mut cols: Vec<Vec<Real>> = Vec::new();
            for key in &boxes {
                cols.push(systematics::response(r, key, true)?);
            }
            for key in &normals {
                cols.push(systematics::response(r, key, false)?);
            }
            responses.push(cols);
        }
        let mut groups = (0..runs.len()).map(|i| vec![i]).collect::<Vec<_>>();
        if let Some(joint) = joint {
            groups = std::iter::once((0..runs.len()).collect())
                .chain(subsets)
                .collect();
            groups.sort();
            groups.dedup();
            let mut offset = 0;
            let ranges = runs
                .iter()
                .map(|r| {
                    let lo = offset;
                    offset += r.selected.len();
                    lo..offset
                })
                .collect::<Vec<_>>();
            let noise = Noise::Cov(joint, String::new());
            factors = groups
                .iter()
                .map(|set| {
                    let rows = set
                        .iter()
                        .flat_map(|&i| ranges[i].clone())
                        .collect::<Vec<_>>();
                    Factor::joint(memo, &noise, &rows)
                })
                .collect::<Run<_>>()?;
            responses = groups
                .iter()
                .map(|set| {
                    (0..boxes.len() + normals.len())
                        .map(|col| {
                            set.iter()
                                .flat_map(|&i| responses[i][col].iter().cloned())
                                .collect()
                        })
                        .collect()
                })
                .collect();
        }
        Ok(Self {
            groups,
            factors,
            responses,
            normals: normals.len(),
            width: 1 + boxes.len() + normals.len(),
        })
    }
    pub(super) fn grams(&self, residuals: Vec<Vec<Real>>) -> Run<Vec<Vec<Vec<Interval>>>> {
        self.factors
            .iter()
            .zip(&self.responses)
            .zip(&self.groups)
            .map(|((f, cols), group)| {
                let r = group
                    .iter()
                    .flat_map(|&i| residuals[i].iter().cloned())
                    .collect();
                let inputs = std::iter::once(r)
                    .chain(cols.iter().cloned())
                    .collect::<Vec<_>>();
                f.gram(&inputs)
            })
            .collect()
    }
    pub(super) fn range(
        &self,
        grams: &[Vec<Vec<Interval>>],
        groups: impl Iterator<Item = usize>,
        marginalize: bool,
    ) -> Run<Interval> {
        let mut g = vec![vec![Interval::from_int(0); self.width]; self.width];
        let groups: Vec<_> = groups.collect();
        let indices = if let Some(i) = self.groups.iter().position(|g| g == &groups) {
            vec![i]
        } else {
            groups
                .iter()
                .map(|&g| {
                    self.groups
                        .iter()
                        .position(|v| v.as_slice() == [g])
                        .ok_or_else(loose)
                })
                .collect::<Run<_>>()?
        };
        for group in indices {
            for (row, delta) in g.iter_mut().zip(&grams[group]) {
                for (v, w) in row.iter_mut().zip(delta) {
                    *v = v.add(w);
                }
            }
        }
        let effective = if marginalize {
            marginalized(&g, self.normals)?
        } else {
            let k = self.width - self.normals;
            g.truncate(k);
            for row in &mut g {
                row.truncate(k);
            }
            g
        };
        let extrema = box_extrema(&effective, None)?;
        Ok(Interval::new(extrema.min.lo, extrema.max.hi))
    }
}

impl<'a> Kernel<'a> {
    pub(super) fn validated_gaussian(
        &mut self,
        ctx: &Ctx<'_>,
        runs: &[ObsRun],
        model: &Model<'a>,
        model_run: Option<&ObsRun>,
        mut joint: Option<CovSandwich>,
    ) -> Run<Outcome> {
        let mut combined;
        let mut residuals = Vec::new();
        let effective = match model {
            Model::Plan(plan) => {
                for r in runs {
                    let pred = self.plan_predictions(ctx, r, plan)?;
                    self.gate_validity(ctx, r, Some(&pred))?;
                    residuals.push(
                        pred.iter()
                            .zip(&r.selected)
                            .map(|(v, &i)| r.vals[i].sub(v))
                            .collect(),
                    );
                }
                runs
            }
            Model::Observable(_) => {
                let m = model_run.expect("evaluated observable model");
                systematics::gate(runs.iter().chain(std::iter::once(m)))?;
                let mut offset = 0;
                combined = Vec::with_capacity(runs.len());
                for observed in runs {
                    if m.vals.len() != observed.vals.len() {
                        return Err(Halt::Blocked(
                            RefusalReason::AxisMismatch,
                            None,
                            "incompatible model row count".into(),
                        ));
                    }
                    let mut converted;
                    let (m, scale) = if m.row_units.is_empty() && observed.row_units.is_empty() {
                        (m, unit_ratio(&m.scale, &observed.scale)?)
                    } else {
                        let scales = (0..observed.vals.len())
                            .map(|i| unit_ratio(m.row_unit(i), observed.row_unit(i)))
                            .collect::<Run<Vec<_>>>()?;
                        converted = m.clone();
                        converted.rescale(&scales)?;
                        for (v, s) in converted.vals.iter_mut().zip(scales) {
                            *v = v.scale(&s);
                        }
                        (&converted, q_one())
                    };
                    let pred: Vec<_> = observed
                        .selected
                        .iter()
                        .map(|&i| m.vals[i].scale(&scale))
                        .collect();
                    self.gate_validity(ctx, observed, Some(&pred))?;
                    require_uncertainty(&observed.unspecified_uncertainty)?;
                    require_uncertainty(&m.unspecified_uncertainty)?;

                    // A residual and its negative have the same chi-square. Work in the units of
                    // the operand supplying the local covariance to preserve its native factor.
                    let (base, other, scale) = if matches!(observed.noise, Noise::Absent) {
                        (m, observed, scale.recip())
                    } else {
                        (observed, m, scale)
                    };
                    let mut r = base.clone();
                    r.selected.clone_from(&observed.selected);
                    residuals.push(
                        r.selected
                            .iter()
                            .map(|&i| base.vals[i].sub(&other.vals[i].scale(&scale)))
                            .collect(),
                    );
                    if !matches!(other.noise, Noise::Absent) {
                        certify_primitive_noise(self.memo, base)?;
                        certify_primitive_noise(self.memo, other)?;
                        let all = (0..r.vals.len()).collect::<Vec<_>>();
                        let mut cov =
                            covariance_block(&base.noise, &all, &q_one())?.ok_or_else(loose)?;
                        let other_cov = covariance_block(&other.noise, &all, &(&scale * &scale))?
                            .ok_or_else(loose)?;
                        if let Some(joint) = &mut joint {
                            let selected =
                                covariance_block(&m.noise, &r.selected, &(&scale * &scale))?
                                    .ok_or_else(loose)?;
                            joint.add_block(&selected, offset);
                        }
                        cov.add_block(&other_cov, 0);
                        r.noise = Noise::Cov(cov, format!("joint:{}:{}", observed.name, m.name));
                    }
                    offset += r.selected.len();
                    for (key, rad) in &other.response_radii {
                        let col = r
                            .response_radii
                            .entry(key.clone())
                            .or_insert_with(|| vec![q_zero(); rad.len()]);
                        for (a, v) in col.iter_mut().zip(rad) {
                            *a += v * scale.abs();
                        }
                    }
                    for (key, col) in &other.shared {
                        r.shared
                            .push((key.clone(), col.iter().map(|w| -w * &scale).collect()));
                    }
                    for bx in &other.boxes {
                        r.boxes.push(BoxTerm {
                            bound: bx.bound.as_ref().map(|b| b * &scale),
                            weights: bx.weights.iter().map(|w| -w).collect(),
                            ..bx.clone()
                        });
                    }
                    combined.push(r);
                }
                &combined
            }
            Model::Bound { .. } => return failed("Gaussian comparisons require predictions"),
        };
        let blocks = Blocks::prepare(self.memo, effective, joint, std::iter::empty())?;
        let grams = blocks.grams(residuals)?;
        let iv = blocks.range(&grams, 0..runs.len(), true)?;
        self.put_bound("chi2.lo", &iv.lo, false);
        self.put_bound("chi2.hi", &iv.hi, true);
        let value = Real::from_interval(iv);
        let mut locals = Env::from([("chi2".to_string(), V::new(value.clone()))]);
        if let Some(pull) = value.pow_rat(1, 2) {
            locals.insert("pull".into(), V::new(pull));
        }
        let hashes = runs
            .iter()
            .filter_map(|r| match &r.noise {
                Noise::Cov(_, s) | Noise::Dense(_, s) => Some(s.as_str()),
                _ => None,
            })
            .collect::<Vec<_>>()
            .join(";");
        let record = self.record(runs, model, "chi2", real_text(&value), "1", Some(hashes));
        let mut outcome = self.verdict(ctx, &locals, "chi2", &value, None, record)?;
        if let Outcome::Conflict { kind, .. } = &mut outcome {
            *kind = ConflictKind::CertifiedEnclosure;
        }
        Ok(outcome)
    }
}
