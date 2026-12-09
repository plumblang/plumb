use super::*;
use crate::linalg::{CertError, EXACT_LDLT_MAX_N, ProjectedSpdCertificate, SpdCertificate, small};
use plumb_domain::data::DenseArtifact;
use std::cell::OnceCell;
use std::ops::Range;
use std::rc::Rc;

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
            || matches!(&r.noise, Noise::Precision(..))
            || matches!(&r.noise,Noise::Sigma(s) if s.len()>EXACT_LDLT_MAX_N)
            || matches!(&r.noise,Noise::Cov(c,_) if c.lo.len()>EXACT_LDLT_MAX_N)
    })
}
pub(super) fn loose() -> Halt {
    Halt::Unresolved("covariance or residual exceeds certified binary64 range".into())
}
fn radius(v: &Interval) -> Q {
    (&v.hi - &v.lo) / q_int(2)
}

pub(super) fn floats(c: &Matrix) -> Run<DenseArtifact> {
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
    Projected(ProjectedSpdCertificate),
    Exact(Ldlt),
    Diagonal(Vec<Real>),
    Direct(precision::PrecisionFactor),
}
impl Factor {
    fn dense_raw(
        memo: &CertificateSession,
        data: &DenseArtifact,
        sel: &[usize],
        fits_dataset_sha256: Option<&str>,
    ) -> Result<Self, CertError> {
        let n = data.shape[0];
        let full = memo.certify(data, fits_dataset_sha256, &(0..n).collect::<Vec<_>>(), data)?;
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
        Ok(Self::Dense(memo.certify(
            data,
            fits_dataset_sha256,
            sel,
            &selected,
        )?))
    }
    fn dense(
        memo: &CertificateSession,
        data: &DenseArtifact,
        sel: &[usize],
        fits_dataset_sha256: Option<&str>,
    ) -> Run<Self> {
        Self::dense_raw(memo, data, sel, fits_dataset_sha256).map_err(Into::into)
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
            Noise::Precision(..) => {
                Self::from_noise(memo, noise, sel).map_err(NoiseFactorError::Definitive)
            }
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
            Noise::Precision(precision, sha) => Ok(Self::Direct(precision.factor(memo, sel, sha)?)),
            Noise::Dense(d, sha) => Self::dense(memo, d, sel, d.exact.then_some(sha.as_str())),
            Noise::Cov(c, _) if c.hi.is_none() => {
                if c.lo.len() > EXACT_LDLT_MAX_N {
                    return Self::dense(memo, &floats(&c.lo)?, sel, None);
                }
                let factor = |m: &Matrix| {
                    ldlt_factor(m)
                        .map(|(l, d)| Self::Exact(Ldlt::new(l, d)))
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

    pub(super) fn with_projection(cov: &Matrix, basis: &Matrix, bound: &Q) -> Run<Self> {
        let coefficients = basis
            .iter()
            .map(|row| {
                row.iter()
                    .map(|value| {
                        value
                            .to_f64()
                            .filter(|&f| Q::from_float(f).as_ref() == Some(value))
                            .ok_or_else(loose)
                    })
                    .collect::<Run<Vec<_>>>()
            })
            .collect::<Run<Vec<_>>>()?;
        let rounding = bound.to_f64().ok_or_else(loose)?;
        let rounding = if Q::from_float(rounding).as_ref().is_some_and(|q| q < bound) {
            rounding.next_up()
        } else {
            rounding
        };
        Ok(Self::Projected(ProjectedSpdCertificate::certify(
            &floats(cov)?,
            &coefficients,
            rounding,
        )?))
    }

    pub(super) fn floor_shift(&self) -> Option<(Q, Q)> {
        match self {
            Self::Direct(_) => None,
            Self::Dense(c) => Some((Q::from_float(c.floor())?, Q::from_float(c.sigma())?)),
            Self::Projected(c) => Some((Q::from_float(c.floor())?, q_zero())),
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
        if let Self::Direct(precision) = self {
            return precision.gram(cols);
        }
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
        let scales = match self {
            Self::Dense(c) => Some(c.scales()),
            Self::Projected(c) => Some(c.scales()),
            _ => None,
        };
        if let Some(scales) = scales {
            let mut x = Vec::new();
            let mut radii = Vec::new();
            for col in cols {
                if col.len() != scales.len() {
                    return Err(loose());
                }
                let mut mid = Vec::new();
                let mut rad = Vec::new();
                for (value, &scale) in col.iter().zip(scales) {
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
                    let m = (v.midpoint() * &s).to_f64().ok_or_else(loose)?;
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
            return Ok(match self {
                Self::Dense(c) => c.gram_scaled(&x, &radii)?,
                Self::Projected(c) => c.gram_scaled(&x, &radii)?,
                _ => unreachable!(),
            });
        }
        if let Self::Exact(f) = self {
            return Ok(f.gram(cols));
        }
        Ok(cols
            .iter()
            .map(|a| {
                cols.iter()
                    .map(|b| match self {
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

fn box_proposal(h: &Matrix, b: &[Q]) -> Vec<Q> {
    let mut preferred = vec![q_zero(); b.len()];
    for i in 0..b.len() {
        if h[i][i].is_positive() {
            preferred[i] = (-(&b[i] + dot(&h[i], &preferred)) / &h[i][i]).clamp(-q_one(), q_one());
        }
    }
    preferred
}

// For a convex quadratic, a singular free Hessian has a flat direction to a
// smaller face, so invertible free blocks and vertices suffice.
fn box_minimizer(h: &Matrix, b: &[Q]) -> Option<Vec<Q>> {
    let n = b.len();
    let preferred = box_proposal(h, b);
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

#[doc(hidden)]
pub struct BoxExtrema {
    pub min: Interval,
    pub max: Interval,
}

#[doc(hidden)]
pub fn box_polynomial(g: &[Vec<Interval>], x: &[Interval]) -> (Interval, Vec<Interval>) {
    let mut products = g.iter().map(|row| {
        row[1..]
            .iter()
            .zip(x)
            .fold(row[0].clone(), |sum, (a, x)| sum.add(&a.mul(x)))
    });
    let constant = products.next().expect("Gram has a residual column");
    let products: Vec<_> = products.collect();
    let score = products
        .iter()
        .zip(x)
        .fold(constant, |sum, (a, x)| sum.add(&a.mul(x)));
    (
        Interval::new(score.lo.max(q_zero()), score.hi.max(q_zero())),
        products,
    )
}

fn box_point(x: &[Q]) -> Vec<Interval> {
    x.iter().cloned().map(Interval::point).collect()
}

fn clamp_to_inner(x: &[Q], inner: &[Q]) -> Vec<Q> {
    x.iter()
        .zip(inner)
        .map(|(v, f)| v.clone().clamp(-f, f.clone()))
        .collect()
}

// Box columns already contain the half-width. The midpoint polynomial is in coordinates [-1,1].
pub(super) fn box_range(g: &[Vec<Interval>]) -> Run<Interval> {
    let bounds = box_extrema(g, None)?;
    Ok(Interval::new(bounds.min.lo, bounds.max.hi))
}

#[doc(hidden)]
pub fn box_extrema(g: &[Vec<Interval>], inner: Option<&[Q]>) -> Run<BoxExtrema> {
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
    if n > MAX_BOX_DIMENSIONS {
        let (range, _) = box_polynomial(g, &vec![Interval::new(-q_one(), q_one()); n]);
        let zero = &g[0][0];
        return Ok(BoxExtrema {
            min: Interval::new(range.lo, zero.hi.clone().max(q_zero())),
            max: Interval::new(zero.lo.clone().max(q_zero()), range.hi),
        });
    }
    let mut h: Matrix = g[1..]
        .iter()
        .map(|r| r[1..].iter().map(Interval::midpoint).collect())
        .collect();
    let b: Vec<Q> = g[0][1..].iter().map(Interval::midpoint).collect();
    let c = g[0][0].midpoint();
    let mut slack: Q = g.iter().flatten().map(radius).sum();
    if ldlt_factor(&h).is_none() {
        // The true Hessian is PSD. The symmetric midpoint error has spectral
        // norm bounded by the largest row sum of radii.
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
    let attained = |x: Vec<Q>| {
        let x = match inner {
            Some(fractions) => clamp_to_inner(&x, fractions),
            None => x,
        };
        box_polynomial(g, &box_point(&x)).0
    };
    Ok(BoxExtrema {
        min: Interval::new((lo - &slack).max(q_zero()), attained(x).hi),
        max: Interval::new(attained(vertex(mask)).lo, hi + &slack),
    })
}

#[derive(Clone)]
struct BoxCoordinate {
    key: String,
    label: String,
    inner: Q,
}

#[doc(hidden)]
pub struct BoxConstraint<'a> {
    pub groups: &'a [usize],
    pub cutoff: &'a Interval,
    pub strict: bool,
    pub marginalize: bool,
}

#[doc(hidden)]
pub enum BoxFeasibility {
    Feasible {
        offsets: BTreeMap<String, Q>,
        scores: Vec<Interval>,
        joint: Interval,
    },
    Infeasible,
    Inconclusive {
        node_limit: Option<usize>,
    },
}

#[doc(hidden)]
pub const MAX_SHARED_BOX_NODES: usize = 128;
const MAX_SHARED_BOX_PROPOSALS: usize = 16;

impl BoxConstraint<'_> {
    fn accepts(&self, upper: &Q) -> bool {
        upper < &self.cutoff.lo || (!self.strict && upper == &self.cutoff.lo)
    }

    fn rejects(&self, lower: &Q) -> bool {
        lower > &self.cutoff.hi || (self.strict && lower == &self.cutoff.hi)
    }
}

#[doc(hidden)]
pub struct Blocks {
    groups: Vec<Vec<usize>>,
    factors: Rc<Vec<Factor>>,
    responses: Vec<Vec<Vec<Real>>>,
    whitened: Vec<OnceCell<Rc<WhitenedGram>>>,
    /// The base whitening of each exact group when `inserted` columns extend an earlier block.
    carried: Vec<Option<Rc<WhitenedGram>>>,
    inserted: Range<usize>,
    normals: usize,
    boxes: Vec<BoxCoordinate>,
}
impl Blocks {
    pub(super) fn has_boxes(&self) -> bool {
        !self.boxes.is_empty()
    }

    #[doc(hidden)]
    pub fn prepare(
        memo: &CertificateSession,
        runs: &[ObsRun],
        joint: Option<CovSandwich>,
        subsets: impl Iterator<Item = Vec<usize>>,
    ) -> Run<Self> {
        Self::prepare_with_box_limit(memo, runs, joint, subsets, MAX_BOX_DIMENSIONS)
    }

    #[doc(hidden)]
    pub fn prepare_with_box_limit(
        memo: &CertificateSession,
        runs: &[ObsRun],
        joint: Option<CovSandwich>,
        subsets: impl Iterator<Item = Vec<usize>>,
        max_boxes: usize,
    ) -> Run<Self> {
        let mut boxes = BTreeMap::new();
        for term in runs.iter().flat_map(|r| &r.boxes) {
            let mut inner = term.inner_fraction.clone();
            if term.strict {
                inner -= &term.inner_fraction / (BigInt::one() << 64);
            }
            let entry = boxes
                .entry(&term.key)
                .or_insert_with(|| (term.label.clone(), q_one()));
            if inner < entry.1 {
                entry.1 = inner;
            }
        }
        let mut local = local_gaussian_sources(runs);
        local.retain(|key| {
            joint.is_none() && !runs.iter().any(|r| r.response_radii.contains_key(*key))
        });
        let normals: BTreeSet<_> = runs
            .iter()
            .flat_map(|r| r.shared.iter().map(|(key, _)| key))
            .filter(|key| !local.contains(key))
            .collect();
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
            for key in boxes.keys() {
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
            let map_joint_err = |err: Halt| match err {
                Halt::Unresolved(detail) => {
                    Halt::Blocked(RefusalReason::NonPositiveDefiniteCovariance, None, detail)
                }
                other => other,
            };
            if joint.hi.is_none() && joint.lo.len() <= EXACT_LDLT_MAX_N {
                let full = Ldlt::factor(&joint.lo).ok_or_else(|| {
                    Halt::Blocked(
                        RefusalReason::NonPositiveDefiniteCovariance,
                        None,
                        "invalid primitive covariance".into(),
                    )
                })?;
                let n = joint.lo.len();
                factors = groups
                    .iter()
                    .map(|set| {
                        let rows = set
                            .iter()
                            .flat_map(|&i| ranges[i].clone())
                            .collect::<Vec<_>>();
                        if rows.iter().copied().eq(0..n) {
                            return Ok(Factor::Exact(full.clone()));
                        }
                        let mut in_rows = vec![false; n];
                        for &r in &rows {
                            in_rows[r] = true;
                        }
                        let decoupled = rows.iter().all(|&i| {
                            joint.lo[i]
                                .iter()
                                .enumerate()
                                .all(|(j, v)| in_rows[j] || v.is_zero())
                        });
                        if decoupled {
                            return Ok(Factor::Exact(full.decoupled_subset(&rows)));
                        }
                        let sub: Matrix = rows
                            .iter()
                            .map(|&i| rows.iter().map(|&j| joint.lo[i][j].clone()).collect())
                            .collect();
                        Ldlt::factor(&sub).map(Factor::Exact).ok_or_else(|| {
                            Halt::Blocked(
                                RefusalReason::NonPositiveDefiniteCovariance,
                                None,
                                "invalid primitive covariance".into(),
                            )
                        })
                    })
                    .collect::<Run<_>>()?;
            } else if joint.hi.is_none() {
                let dense = floats(&joint.lo).map_err(map_joint_err)?;
                let dense_data: &[f64] = &dense.data;
                let n = dense.shape[0];
                let full_cert = memo
                    .certify(&dense, None, &(0..n).collect::<Vec<_>>(), &dense)
                    .map_err(|e| map_joint_err(e.into()))?;
                factors = groups
                    .iter()
                    .map(|set| {
                        let rows = set
                            .iter()
                            .flat_map(|&i| ranges[i].clone())
                            .collect::<Vec<_>>();
                        if rows.iter().copied().eq(0..n) {
                            return Ok(Factor::Dense(full_cert.clone()));
                        }
                        let selected = DenseArtifact {
                            shape: vec![rows.len(); 2],
                            data: rows
                                .iter()
                                .flat_map(|&i| rows.iter().map(move |&j| dense_data[i * n + j]))
                                .collect(),
                            exact: dense.exact,
                        };
                        memo.certify(&dense, None, &rows, &selected)
                            .map(Factor::Dense)
                            .map_err(|e| map_joint_err(e.into()))
                    })
                    .collect::<Run<_>>()?;
            } else {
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
            }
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
        if boxes.len() > max_boxes {
            return Err(too_many_boxes(boxes.len(), max_boxes));
        }
        Ok(Self {
            whitened: (0..groups.len()).map(|_| OnceCell::new()).collect(),
            carried: vec![None; groups.len()],
            inserted: 0..0,
            groups,
            factors: Rc::new(factors),
            responses,
            normals: normals.len(),
            boxes: boxes
                .into_iter()
                .map(|(key, (label, inner))| BoxCoordinate {
                    key: key.clone(),
                    label,
                    inner,
                })
                .collect(),
        })
    }
    /// The same blocks with further bounded coordinates in [-1, 1]: `columns[run][k]` is the response
    /// of the selected rows of `run` to coordinate `k`. Exclusion over the enlarged box covers every
    /// assignment of the original coordinates.
    #[doc(hidden)]
    pub fn with_bounded_columns(&self, columns: &[Vec<Vec<Real>>], label: &str) -> Self {
        let count = columns.first().map_or(0, Vec::len);
        let at = self.boxes.len();
        let responses = self
            .groups
            .iter()
            .zip(&self.responses)
            .map(|(group, existing)| {
                let mut cols = existing.clone();
                for k in (0..count).rev() {
                    let col = group
                        .iter()
                        .flat_map(|&run| columns[run][k].iter().cloned())
                        .collect();
                    cols.insert(at, col);
                }
                cols
            })
            .collect();
        let mut boxes = self.boxes.clone();
        boxes.extend((0..count).map(|k| BoxCoordinate {
            key: format!("{label}.{k}"),
            label: label.to_owned(),
            inner: q_one(),
        }));
        Self {
            groups: self.groups.clone(),
            factors: self.factors.clone(),
            responses,
            whitened: (0..self.groups.len()).map(|_| OnceCell::new()).collect(),
            carried: self.whitened.iter().map(|w| w.get().cloned()).collect(),
            inserted: at..at + count,
            normals: self.normals,
            boxes,
        }
    }

    pub(super) fn bounded_dimensions(&self) -> usize {
        self.boxes.len()
    }

    /// The minimizer over [-1, 1]^n of the midpoint quadratic of an effective score, as a proposal.
    pub(super) fn argmin(
        &self,
        grams: &[Vec<Vec<Interval>>],
        groups: impl Iterator<Item = usize>,
        marginalize: bool,
    ) -> Option<Vec<Q>> {
        let g = self.effective_gram(grams, groups, marginalize).ok()?;
        let n = g.len() - 1;
        if n == 0 || n > MAX_BOX_DIMENSIONS {
            return None;
        }
        let h: Matrix = g[1..]
            .iter()
            .map(|r| r[1..].iter().map(Interval::midpoint).collect())
            .collect();
        let b: Vec<Q> = g[0][1..].iter().map(Interval::midpoint).collect();
        box_minimizer(&h, &b)
    }

    #[doc(hidden)]
    pub fn grams(&self, residuals: Vec<Vec<Real>>) -> Run<Vec<Vec<Vec<Interval>>>> {
        self.factors
            .iter()
            .zip(&self.responses)
            .zip(&self.groups)
            .zip(self.whitened.iter().zip(&self.carried))
            .map(|(((f, cols), group), (whitened, carried))| {
                let r: Vec<_> = group
                    .iter()
                    .flat_map(|&i| residuals[i].iter().cloned())
                    .collect();
                if let Factor::Exact(factor) = f {
                    let fixed = whitened.get_or_init(|| {
                        Rc::new(match carried {
                            Some(base) => factor.whiten_extended_gram(base, cols, &self.inserted),
                            None => factor.whiten_gram(cols),
                        })
                    });
                    return Ok(factor.residual_gram(&r, fixed));
                }
                let inputs = std::iter::once(r)
                    .chain(cols.iter().cloned())
                    .collect::<Vec<_>>();
                f.gram(&inputs)
            })
            .collect()
    }
    #[doc(hidden)]
    pub fn range(
        &self,
        grams: &[Vec<Vec<Interval>>],
        groups: impl Iterator<Item = usize>,
        marginalize: bool,
    ) -> Run<Interval> {
        let extrema = self.extrema(grams, groups, marginalize)?;
        Ok(Interval::new(extrema.min.lo, extrema.max.hi))
    }

    fn inner(&self) -> Vec<Q> {
        self.boxes.iter().map(|b| b.inner.clone()).collect()
    }

    #[doc(hidden)]
    pub fn extrema(
        &self,
        grams: &[Vec<Vec<Interval>>],
        groups: impl Iterator<Item = usize>,
        marginalize: bool,
    ) -> Run<BoxExtrema> {
        let g = self.effective_gram(grams, groups, marginalize)?;
        let inner = self.inner();
        box_extrema(&g, Some(&inner))
    }

    #[doc(hidden)]
    pub fn effective_gram(
        &self,
        grams: &[Vec<Vec<Interval>>],
        groups: impl Iterator<Item = usize>,
        marginalize: bool,
    ) -> Run<Vec<Vec<Interval>>> {
        let width = 1 + self.boxes.len() + self.normals;
        let mut g = vec![vec![Interval::from_int(0); width]; width];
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
        if marginalize {
            marginalized(&g, self.normals)
        } else {
            let k = width - self.normals;
            g.truncate(k);
            for row in &mut g {
                row.truncate(k);
            }
            Ok(g)
        }
    }

    /// Certify one normalized offset vector for all cuts, or exclude the entire outer box.
    /// Scoped witnesses should fix shared Gaussian pulls at zero. Marginalizing those
    /// pulls separately per cut is a relaxation for exclusion.
    #[doc(hidden)]
    pub fn check_shared_box_feasibility(
        &self,
        grams: &[Vec<Vec<Interval>>],
        constraints: &[BoxConstraint<'_>],
        joint_groups: &[usize],
        joint_marginalize: bool,
    ) -> Run<BoxFeasibility> {
        let effective = constraints
            .iter()
            .map(|cut| self.effective_gram(grams, cut.groups.iter().copied(), cut.marginalize))
            .collect::<Run<Vec<_>>>()?;
        let inner = self.inner();
        let n = inner.len();
        let outer = vec![Interval::new(-q_one(), q_one()); n];
        let mut pending = std::collections::VecDeque::from([outer]);
        let feasible = |x: &[Q], scores: Vec<Interval>| {
            let g = self.effective_gram(grams, joint_groups.iter().copied(), joint_marginalize)?;
            Ok(BoxFeasibility::Feasible {
                offsets: self
                    .boxes
                    .iter()
                    .zip(x)
                    .map(|(b, x)| (b.key.clone(), x.clone()))
                    .collect(),
                scores,
                joint: box_polynomial(&g, &box_point(x)).0,
            })
        };
        let certify = |x: &[Q], domain: &[Interval]| {
            let point = box_point(x);
            let displacement: Vec<_> = domain.iter().zip(&point).map(|(a, x)| a.sub(x)).collect();
            let mut scores = Vec::with_capacity(effective.len());
            for (g, cut) in effective.iter().zip(constraints) {
                let (score, half_gradient) = box_polynomial(g, &point);
                // A covariance Gram (including its Gaussian Schur complement) is PSD,
                // so the tangent at x bounds its score from below throughout the sub-box.
                let lower = half_gradient
                    .iter()
                    .zip(&displacement)
                    .fold(score.lo.clone(), |sum, (a, d)| sum + q_int(2) * a.mul(d).lo)
                    .max(q_zero());
                if cut.rejects(&lower) {
                    return (true, None);
                }
                scores.push(score);
            }
            let passes = constraints
                .iter()
                .zip(&scores)
                .all(|(cut, score)| cut.accepts(&score.hi));
            (false, passes.then_some(scores))
        };

        let mut sensitivity = vec![q_zero(); n];
        for (g, cut) in effective.iter().zip(constraints) {
            let scale = cut.cutoff.hi.abs().max(q_one());
            for (b, row) in sensitivity.iter_mut().zip(&g[1..]) {
                let bound = row.iter().map(|v| v.lo.abs().max(v.hi.abs())).sum::<Q>() / &scale;
                if bound > *b {
                    *b = bound;
                }
            }
        }

        for checked in 0..MAX_SHARED_BOX_NODES {
            let Some(mut domain) = pending.pop_front() else {
                break;
            };
            let center: Vec<_> = domain.iter().map(Interval::midpoint).collect();
            let (excluded, scores) = certify(&center, &domain);
            if excluded {
                continue;
            }
            let x = clamp_to_inner(&center, &inner);
            if x == center {
                if let Some(scores) = scores {
                    return feasible(&x, scores);
                }
            } else {
                let (excluded, scores) = certify(&x, &domain);
                if excluded {
                    continue;
                }
                if let Some(scores) = scores {
                    return feasible(&x, scores);
                }
            }
            if checked == 0 {
                for g in effective.iter().take(MAX_SHARED_BOX_PROPOSALS) {
                    let h = g[1..]
                        .iter()
                        .map(|r| r[1..].iter().map(Interval::midpoint).collect())
                        .collect();
                    let b: Vec<_> = g[0][1..].iter().map(Interval::midpoint).collect();
                    let x = clamp_to_inner(&box_proposal(&h, &b), &inner);
                    let (excluded, scores) = certify(&x, &domain);
                    if excluded {
                        return Ok(BoxFeasibility::Infeasible);
                    }
                    if let Some(scores) = scores {
                        return feasible(&x, scores);
                    }
                }
            }
            let Some((i, axis)) = domain
                .iter()
                .enumerate()
                .filter(|(i, v)| !sensitivity[*i].is_zero() && !v.is_point())
                .max_by_key(|(i, v)| &sensitivity[*i] * v.width())
            else {
                return Ok(BoxFeasibility::Inconclusive { node_limit: None });
            };
            let lo = Interval::new(axis.lo.clone(), center[i].clone());
            let hi = Interval::new(center[i].clone(), axis.hi.clone());
            let mut left = domain.clone();
            left[i] = lo;
            domain[i] = hi;
            pending.push_back(left);
            pending.push_back(domain);
        }
        Ok(if pending.is_empty() {
            BoxFeasibility::Infeasible
        } else {
            BoxFeasibility::Inconclusive {
                node_limit: Some(MAX_SHARED_BOX_NODES),
            }
        })
    }
}

impl<'a> Kernel<'a> {
    pub(super) fn validated_gaussian(
        &mut self,
        ctx: &Ctx<'_>,
        runs: &[ObsRun],
        model: &Model<'a>,
        model_run: Option<&ObsRun>,
        joint: Option<CovSandwich>,
    ) -> Run<Outcome> {
        let mut combined: Vec<ObsRun>;
        let mut residuals = Vec::new();
        let mut defect = q_zero();
        let inputs = runs.iter().chain(model_run);
        for run in inputs.clone() {
            defect += self.factor_defect(run, inputs.clone())?;
        }
        let effective = match model {
            Model::Plan(plan) => {
                let mut shifts = Vec::with_capacity(runs.len());
                for r in runs {
                    let pred = self.plan_predictions(ctx, r, plan)?;
                    self.check_factor_predictions(r, &pred)?;
                    self.gate_validity(ctx, r, Some(&pred))?;
                    residuals.push(
                        pred.iter()
                            .zip(&r.selected)
                            .map(|(v, &i)| r.vals[i].sub(v))
                            .collect(),
                    );
                    shifts.push(self.theory_boxes(ctx, r, plan)?);
                }
                if shifts.iter().all(Vec::is_empty) {
                    runs
                } else {
                    combined = runs
                        .iter()
                        .zip(shifts)
                        .map(|(r, boxes)| {
                            let mut shifted = r.clone();
                            shifted.subtract_prediction_shifts(boxes);
                            shifted
                        })
                        .collect();
                    &combined
                }
            }
            Model::Observable(_) => {
                let m = model_run.expect("evaluated observable model");
                systematics::gate(runs.iter().chain(std::iter::once(m)))?;
                combined = Vec::with_capacity(runs.len());
                for observed in runs {
                    if m.vals.len() != observed.vals.len() {
                        return Err(Halt::Blocked(
                            RefusalReason::AxisMismatch,
                            None,
                            "incompatible model row count".into(),
                        ));
                    }
                    for (factor_run, other) in [(observed, m), (m, observed)] {
                        if let Some(f) = self.factors.get(&factor_run.name)
                            && !f.validity_domain.is_empty()
                        {
                            if !matches!(other.noise, Noise::Absent)
                                || !other.shared.is_empty()
                                || !other.boxes.is_empty()
                            {
                                return Err(Halt::Unresolved(format!(
                                    "the shared coordinate of two uncertain operands is uncertified within the validity domain of `{}`",
                                    factor_run.name
                                )));
                            }
                            let pred = factor_run
                                .selected
                                .iter()
                                .map(|&i| {
                                    let ratio =
                                        unit_ratio(other.row_unit(i), factor_run.row_unit(i))?;
                                    Ok(other.vals[i].scale(&ratio))
                                })
                                .collect::<Run<Vec<_>>>()?;
                            self.check_factor_predictions(factor_run, &pred)?;
                        }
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
                        if joint.is_none() {
                            let all = (0..r.vals.len()).collect::<Vec<_>>();
                            let mut cov =
                                covariance_block(&base.noise, &all, &q_one())?.ok_or_else(loose)?;
                            let other_cov =
                                covariance_block(&other.noise, &all, &(&scale * &scale))?
                                    .ok_or_else(loose)?;
                            cov.add_block(&other_cov, 0);
                            r.noise =
                                Noise::Cov(cov, format!("joint:{}:{}", observed.name, m.name));
                        }
                    }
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
        let extrema = blocks.extrema(&grams, 0..runs.len(), true)?;
        let min_hi = extrema.min.hi + &defect;
        let max_lo = extrema.max.lo - &defect;
        let systematics = (min_hi < max_lo).then(|| {
            let labels = blocks
                .boxes
                .iter()
                .enumerate()
                .filter(|(i, _)| {
                    blocks.responses.iter().any(|cols| {
                        cols[*i]
                            .iter()
                            .any(|v| !v.exact().is_some_and(Zero::is_zero))
                    })
                })
                .map(|(_, b)| b.label.clone())
                .collect();
            (labels, Interval::new(min_hi, max_lo))
        });
        let iv = factors::with_defect(Interval::new(extrema.min.lo, extrema.max.hi), &defect);
        self.put_bound("chi2.lo", &iv.lo, false);
        self.put_bound("chi2.hi", &iv.hi, true);
        let value = Real::from_interval(iv);
        let mut locals = Env::from([("chi2".to_string(), V::new(value.clone()))]);
        if let Some(pull) = value.pow_rat(1, 2) {
            locals.insert("pull".into(), V::new(pull));
        } else if !defect.is_zero() && self.accepts().iter().any(|expr| expr.reads("pull")) {
            return Err(Halt::Unresolved(
                "the defect enclosure crosses zero and cannot certify a pull".into(),
            ));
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
        let dof = runs.iter().map(|r| r.selected.len()).sum();
        let mut outcome = self.gaussian_verdict(ctx, &locals, dof, systematics, record)?;
        if let Outcome::Conflict { kind, .. } = &mut outcome {
            *kind = ConflictKind::CertifiedEnclosure;
        }
        Ok(outcome)
    }
}
