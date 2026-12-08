use super::dense::{Lower, dot};
use crate::num::{Interval, Q};
use num_traits::{Signed, Zero};
use plumb_domain::data::DenseArtifact;
use std::hint::black_box;

const U: f64 = f64::EPSILON / 2.;
const ETA: f64 = f64::from_bits(1);
#[doc(hidden)]
pub const MIN_SCALED_ENTRY: f64 = f64::from_bits(623u64 << 52);

#[derive(Debug)]
pub enum CertError {
    NonPositive(String),
    Asymmetric(String),
    Indefinite(String),
    Loose(String),
}

fn loose() -> CertError {
    CertError::Loose("bound exceeds certified binary64 range".into())
}
#[doc(hidden)]
pub fn q(x: f64) -> Result<Q, CertError> {
    Q::from_float(x).ok_or_else(loose)
}
fn up(x: f64) -> f64 {
    x.next_up()
}
fn gamma(n: usize) -> f64 {
    let nu = n as f64 * U;
    up(nu / (1. - nu))
}
fn cholesky_shift(n: usize) -> f64 {
    8. * n as f64 * gamma(n + 1) + 8. * U
}
fn binary64_round_to_nearest() -> bool {
    let one = black_box(1.);
    let half = black_box(U);
    let sub = black_box(f64::from_bits(1 << 51));
    one + half == one
        && one + black_box(half.next_up()) == one.next_up()
        && black_box(one.next_up()) + half == one.next_up().next_up()
        && black_box(f64::MIN_POSITIVE) * black_box(0.5) == f64::from_bits(1 << 51)
        && sub + sub == f64::MIN_POSITIVE
}
fn require_binary64() -> Result<(), CertError> {
    if binary64_round_to_nearest() {
        Ok(())
    } else {
        Err(CertError::Loose(
            "host arithmetic is not IEEE binary64 round-to-nearest".into(),
        ))
    }
}

struct ScaledMatrix {
    a: Vec<f64>,
    scales: Vec<f64>,
    band: usize,
    norm: f64,
}
struct Proposal {
    z: Vec<f64>,
    abs_z: Vec<f64>,
    residual: Vec<f64>,
    errors: Vec<f64>,
    norm: f64,
}
#[derive(Clone)]
pub struct SpdCertificate {
    pub(super) memo_key: Option<String>,
    #[doc(hidden)]
    pub a: Vec<f64>,
    factor: Lower,
    scales: Vec<f64>,
    spans: Vec<std::ops::Range<usize>>,
    floor: f64,
    spectral_floor: std::sync::OnceLock<f64>,
    exact: bool,
}

impl SpdCertificate {
    fn scale(
        c: &DenseArtifact,
        mut entry_radii: Option<&mut [f64]>,
    ) -> Result<ScaledMatrix, CertError> {
        require_binary64()?;
        let [n, m] = c.shape[..] else {
            return Err(loose());
        };
        if n == 0 || m != n || n.checked_mul(n) != Some(c.data.len()) {
            return Err(loose());
        }
        let mut scales = Vec::with_capacity(n);
        for i in 0..n {
            let d = c.data[i * n + i];
            if d < 0. {
                return Err(CertError::Indefinite(format!("negative diagonal at {i}")));
            }
            if d == 0. {
                return Err(CertError::NonPositive(format!(
                    "nonpositive diagonal at {i}"
                )));
            }
            if !d.is_normal() {
                return Err(loose());
            }
            let e = ((d.to_bits() >> 52) as i32) - 1023;
            scales.push(f64::from_bits(((1023 - e.div_euclid(2)) as u64) << 52));
        }
        let mut a = vec![0.; n * n];
        let mut band = 0;
        let mut norm = 0f64;
        for i in 0..n {
            let mut sum = 0.;
            for j in 0..n {
                let v = c.data[i * n + j];
                if v != c.data[j * n + i] {
                    return Err(CertError::Asymmetric(format!("asymmetric at ({i}, {j})")));
                }
                if v == 0. {
                    continue;
                }
                let w = if let Some(radii) = &mut entry_radii {
                    // The product of the two power-of-two scales is exactly representable.
                    let w = v * (scales[i] * scales[j]);
                    if i != j && w.abs() < MIN_SCALED_ENTRY {
                        let radius = &mut radii[i * n + j];
                        *radius = up(*radius + v.abs());
                        continue;
                    }
                    w
                } else {
                    let t = v * scales[i];
                    if !t.is_normal() {
                        return Err(loose());
                    }
                    t * scales[j]
                };
                if !w.is_normal() || w.abs() < MIN_SCALED_ENTRY {
                    return Err(loose());
                }
                a[i * n + j] = w;
                sum = up(sum + w.abs());
                band = band.max(i.abs_diff(j));
            }
            norm = norm.max(sum);
        }
        Ok(ScaledMatrix {
            a,
            scales,
            band,
            norm,
        })
    }
    pub(crate) fn breakdown_direction(c: &DenseArtifact) -> Option<Vec<f64>> {
        let ScaledMatrix {
            a, scales, band, ..
        } = Self::scale(c, None).ok()?;
        let n = scales.len();
        let sigma = cholesky_shift(n);
        let (_, mut v) = Lower::factor(&a, n, band, sigma).ok()?.err()?;
        v.resize(n, 0.);
        for (x, s) in v.iter_mut().zip(scales) {
            *x *= s;
        }
        Some(v)
    }
    pub fn certify(c: &DenseArtifact) -> Result<Self, CertError> {
        let scaled = Self::scale(c, None)?;
        let sigma = cholesky_shift(scaled.scales.len());
        Self::certify_scaled(scaled, c.exact, None, sigma)
    }

    fn certify_scaled(
        scaled: ScaledMatrix,
        exact: bool,
        entry_radii: Option<&[f64]>,
        sigma: f64,
    ) -> Result<Self, CertError> {
        let ScaledMatrix {
            a,
            scales,
            band,
            norm,
        } = scaled;
        let n = scales.len();
        let factor = match Lower::factor(&a, n, band, sigma)? {
            Ok(f) => f,
            Err((j, x)) => {
                // A failed pivot of the shifted matrix alone says nothing about the unshifted one.
                let g = gamma(x.len() + 8);
                let mut score = Interval::from_int(0);
                for (i, &xi) in x.iter().enumerate() {
                    let row = &a[i * n..i * n + x.len()];
                    let mut ax = dot_box(row, &x, g)?;
                    if !exact {
                        let abs = row.iter().zip(&x).map(|(a, b)| (a * b).abs()).sum();
                        let rounding = q(up(2. * U * abs_upper(abs, g, x.len())))?;
                        ax.lo -= &rounding;
                        ax.hi += rounding;
                    }
                    if let Some(radii) = entry_radii {
                        let rounding = q(weighted_radius(&x, &radii[i * n..i * n + x.len()], g))?;
                        ax.lo -= &rounding;
                        ax.hi += rounding;
                    }
                    score = score.add(&Interval::point(q(xi)?).mul(&ax));
                }
                return Err(if score.hi.is_negative() {
                    CertError::Indefinite(format!("negative quadratic witness at pivot {j}"))
                } else {
                    CertError::Loose(format!(
                        "could not certify scaled shift {sigma} at pivot {j}"
                    ))
                });
            }
        };
        Self::with_floor(a, factor, scales, band, sigma, exact, norm)
    }

    #[doc(hidden)]
    pub fn with_floor(
        a: Vec<f64>,
        factor: Lower,
        scales: Vec<f64>,
        band: usize,
        sigma: f64,
        exact: bool,
        norm: f64,
    ) -> Result<Self, CertError> {
        let floor = Self::cholesky_floor(&a, &factor, scales.len(), band, sigma, exact, norm);
        if !floor.is_finite() || floor <= 0. {
            return Err(CertError::Loose(
                "scaled lambda_min floor is not positive".into(),
            ));
        }
        Ok(Self::from_trusted_parts(
            a, factor, scales, band, floor, exact,
        ))
    }

    fn cholesky_floor(
        a: &[f64],
        factor: &Lower,
        n: usize,
        band: usize,
        sigma: f64,
        exact: bool,
        norm: f64,
    ) -> f64 {
        let g = gamma(n + 1);
        let mut cols = vec![0.; n];
        for i in 0..n {
            let lo = i.saturating_sub(band);
            for (v, f) in cols[lo..=i].iter_mut().zip(&factor.row(i)[lo..]) {
                *v = up(*v + f.abs());
            }
        }
        let mut residual_norm = 0f64;
        let mut shift_error = 0f64;
        for i in 0..n {
            let lo = i.saturating_sub(band);
            let s = factor.row(i)[lo..]
                .iter()
                .zip(&cols[lo..=i])
                .fold(0., |s, (f, c)| up(s + up(f.abs() * c)));
            residual_norm = residual_norm.max(s);
            shift_error = shift_error.max(up((a[i * n + i] - sigma).abs() * 2. * U));
        }
        let mut floor = (sigma - up(g * residual_norm)).next_down();
        for error in [
            shift_error,
            up((n as f64 * (n + 1) as f64) * ETA),
            if exact { 0. } else { up(2. * U * norm) },
        ] {
            floor = (floor - error).next_down();
        }
        floor
    }

    pub(crate) fn from_trusted_parts(
        a: Vec<f64>,
        factor: Lower,
        scales: Vec<f64>,
        band: usize,
        floor: f64,
        exact: bool,
    ) -> Self {
        let n = scales.len();
        let spans = a
            .chunks_exact(n)
            .enumerate()
            .map(|(i, r)| {
                let lo = i.saturating_sub(band);
                let hi = (i + band + 1).min(n);
                let first = lo + r[lo..=i].iter().position(|v| *v != 0.).unwrap_or(i - lo);
                let last = i + r[i..hi].iter().rposition(|v| *v != 0.).unwrap_or(0);
                first..last + 1
            })
            .collect();
        Self {
            memo_key: None,
            a,
            factor,
            scales,
            spans,
            floor,
            spectral_floor: std::sync::OnceLock::new(),
            exact,
        }
    }
    /// Digest assigned to a newly certified matrix by a memo-enabled check.
    pub fn memo_key(&self) -> Option<&str> {
        self.memo_key.as_deref()
    }
    pub fn floor(&self) -> f64 {
        self.floor
    }
    /// A lower bound for the smallest eigenvalue of the scaled matrix, at least
    /// `floor`, from a second factorization shifted just below an inverse-iteration
    /// estimate of that eigenvalue. A projected certificate's center must not use it:
    /// its floor also absorbs the projection error.
    pub fn spectral_floor(&self) -> f64 {
        *self.spectral_floor.get_or_init(|| {
            let n = self.scales.len();
            let mut x: Vec<f64> = (0..n)
                .map(|i| (i as f64 * 0.618_033_988_749_894_9).fract() - 0.5)
                .collect();
            let mut growth = 0.;
            for _ in 0..16 {
                let y: Vec<f64> = self
                    .factor
                    .solve::<1>(&[x])
                    .into_iter()
                    .map(|[v]| v)
                    .collect();
                growth = dot(&y, &y).sqrt();
                if !growth.is_normal() {
                    return self.floor;
                }
                x = y.into_iter().map(|v| v / growth).collect();
            }
            let band = self
                .spans
                .iter()
                .enumerate()
                .map(|(i, span)| (i - span.start).max(span.end - 1 - i))
                .max()
                .unwrap_or(0);
            let norm = self
                .a
                .chunks_exact(n)
                .map(|row| row.iter().fold(0., |sum, v| up(sum + v.abs())))
                .fold(0., f64::max);
            [0.5, 0.125]
                .into_iter()
                .map(|fraction| fraction / growth)
                .find_map(|sigma| {
                    let Ok(Ok(shifted)) = Lower::factor(&self.a, n, band, sigma) else {
                        return None;
                    };
                    let floor =
                        Self::cholesky_floor(&self.a, &shifted, n, band, sigma, self.exact, norm);
                    floor.is_finite().then_some(floor)
                })
                .map_or(self.floor, |floor| floor.max(self.floor))
        })
    }
    pub fn sigma(&self) -> f64 {
        cholesky_shift(self.scales.len())
    }
    #[doc(hidden)]
    pub fn packed(&self) -> &[f64] {
        self.factor.packed()
    }
    #[doc(hidden)]
    pub fn restore(
        c: &DenseArtifact,
        exponents: &[i16],
        sigma: f64,
        floor: f64,
        packed: Vec<f64>,
    ) -> Option<Self> {
        let ScaledMatrix {
            a,
            scales,
            band,
            norm,
        } = Self::scale(c, None).ok()?;
        let n = scales.len();
        if !floor.is_finite()
            || floor <= 0.
            || floor > sigma
            || sigma != cholesky_shift(n)
            || !scales
                .iter()
                .map(|s| ((s.to_bits() >> 52) as i16) - 1023)
                .eq(exponents.iter().copied())
        {
            return None;
        }
        let factor = Lower::from_packed(n, band, packed)?;
        let cert = Self::with_floor(a, factor, scales, band, sigma, c.exact, norm).ok()?;
        if floor > cert.floor {
            return None;
        }
        Some(cert)
    }
    pub(super) fn matches_matrix(&self, c: &DenseArtifact) -> bool {
        let n = self.scales.len();
        c.shape == [n, n]
            && c.exact == self.exact
            && self.a.len() == c.data.len()
            && self
                .a
                .iter()
                .zip(c.data.iter())
                .enumerate()
                .all(|(k, (a, b))| *a == (*b * self.scales[k / n]) * self.scales[k % n])
    }
    pub fn scales(&self) -> &[f64] {
        &self.scales
    }

    /// Apply the certified matrix S P S to a column in coordinates S^{-1} x.
    pub(crate) fn direct_product_scaled(
        &self,
        column: &[f64],
        radii: &[f64],
    ) -> Result<Vec<Interval>, CertError> {
        require_binary64()?;
        let n = self.scales.len();
        if column.len() != n
            || radii.len() != n
            || column.iter().any(|v| !v.is_finite())
            || radii.iter().any(|r| !r.is_finite() || *r < 0.)
        {
            return Err(loose());
        }
        let g = gamma(n + 8);
        let rounding = if self.exact { 0. } else { 2. * U };
        self.a
            .chunks_exact(n)
            .zip(&self.spans)
            .map(|(row, span)| {
                let row = &row[span.clone()];
                let values = &column[span.clone()];
                let uncertainty = &radii[span.clone()];
                let center = dot(row, values);
                let abs = row.iter().zip(values).map(|(a, b)| (a * b).abs()).sum();
                let input = row.iter().zip(uncertainty).map(|(a, b)| a.abs() * b).sum();
                let error = up(dot_error(abs, g, n) + abs_upper(input, g, n));
                let error =
                    up(error + up(rounding * up(abs_upper(abs, g, n) + abs_upper(input, g, n))));
                Ok(Interval::new(
                    q((center - error).next_down())?,
                    q(up(center + error))?,
                ))
            })
            .collect()
    }

    fn proposals<const K: usize>(
        &self,
        cols: &[Vec<f64>],
        radii: &[Vec<f64>],
        g: f64,
        entry_radii: Option<&[f64]>,
    ) -> Result<Vec<Proposal>, CertError> {
        let n = self.scales.len();
        let z = self.factor.solve::<K>(cols);
        let mut result = cols
            .iter()
            .map(|_| Proposal {
                z: Vec::with_capacity(n),
                abs_z: Vec::with_capacity(n),
                residual: Vec::with_capacity(n),
                errors: Vec::with_capacity(n),
                norm: 0.,
            })
            .collect::<Vec<_>>();
        for (i, row) in self.a.chunks_exact(n).enumerate() {
            let span = self.spans[i].clone();
            let mut ax = [0.; K];
            let mut abs = [0.; K];
            for (&a, v) in row[span.clone()].iter().zip(&z[span]) {
                for k in 0..K {
                    let prod = a * v[k];
                    ax[k] += prod;
                    abs[k] += prod.abs();
                }
            }
            for (k, p) in result.iter_mut().enumerate() {
                let rv = cols[k][i] - ax[k];
                let du = if self.exact { 0. } else { 2. * U };
                let mut err = up(
                    up(dot_error(abs[k], g, n) + up(du * abs_upper(abs[k], g, n)))
                        + up(radii[k][i] + up(2. * U * rv.abs() + ETA)),
                );
                if let Some(radii) = entry_radii {
                    let sum = z
                        .iter()
                        .zip(&radii[i * n..][..n])
                        .map(|(v, d)| v[k].abs() * d)
                        .sum();
                    err = up(err + abs_upper(sum, g, n));
                }
                let bound = up(rv.abs() + err);
                p.norm = up(p.norm + up(bound * bound));
                p.z.push(z[i][k]);
                p.abs_z.push(z[i][k].abs());
                p.residual.push(rv);
                p.errors.push(err);
            }
        }
        for p in &mut result {
            if !p.norm.is_finite() {
                return Err(loose());
            }
            p.norm = up(p.norm.sqrt());
        }
        Ok(result)
    }
    /// Columns and absolute radii are in scaled coordinates S*x.
    pub fn gram_scaled(
        &self,
        columns: &[Vec<f64>],
        radii: &[Vec<f64>],
    ) -> Result<Vec<Vec<Interval>>, CertError> {
        self.gram_with_covariance_radii(columns, radii, None)
    }

    fn gram_with_covariance_radii(
        &self,
        columns: &[Vec<f64>],
        radii: &[Vec<f64>],
        entry_radii: Option<&[f64]>,
    ) -> Result<Vec<Vec<Interval>>, CertError> {
        let n = self.scales.len();
        if columns.len() != radii.len()
            || columns.iter().zip(radii).any(|(x, r)| {
                x.len() != n
                    || r.len() != n
                    || x.iter().any(|v| !v.is_finite())
                    || r.iter().any(|v| !v.is_finite() || *v < 0.)
            })
        {
            return Err(loose());
        }
        let g = gamma(n + 8);
        let mut proposals = Vec::new();
        for (xs, rs) in columns.chunks(8).zip(radii.chunks(8)) {
            if xs.len() == 1 {
                proposals.extend(self.proposals::<1>(xs, rs, g, entry_radii)?);
            } else {
                proposals.extend(self.proposals::<8>(xs, rs, g, entry_radii)?);
            }
        }
        let zero: Vec<_> = columns
            .iter()
            .zip(radii)
            .map(|(c, r)| c.iter().chain(r).all(|v| *v == 0.))
            .collect();
        // Interval residuals make the quadratic remainder the dominant width.
        let floor = if entry_radii.is_none() && radii.iter().flatten().any(|r| *r > 0.) {
            self.spectral_floor()
        } else {
            self.floor
        };
        let k = columns.len();
        let mut gram = vec![vec![Interval::from_int(0); k]; k];
        for (i, _) in columns.iter().enumerate() {
            for (j, _) in columns[..=i].iter().enumerate() {
                if zero[i] || zero[j] {
                    continue;
                }
                let enclose = |i: usize, j: usize| -> Result<Interval, CertError> {
                    let (pi, pj) = (&proposals[i], &proposals[j]);
                    let (a, ae) = dot_estimate(&pi.z, &columns[j], g);
                    let (b, be) = dot_estimate(&pi.residual, &pj.z, g);
                    let err = up(up(ae + be)
                        + up(abs_upper(dot(&pi.abs_z, &radii[j]), g, n)
                            + abs_upper(dot(&pi.errors, &pj.abs_z), g, n)));
                    let remainder = up(up(pi.norm * pj.norm) / floor);
                    let lower = ((a + b).next_down() - err).next_down();
                    let upper = up(up(a + b) + err);
                    Ok(Interval::new(
                        q(if i == j {
                            lower
                        } else {
                            (lower - remainder).next_down()
                        })?,
                        q(up(upper + remainder))?,
                    ))
                };
                let mut v = enclose(i, j)?;
                if i != j {
                    let w = enclose(j, i)?;
                    v.lo = v.lo.max(w.lo);
                    v.hi = v.hi.min(w.hi);
                } else {
                    v.lo = v.lo.max(Q::zero());
                }
                if v.lo > v.hi {
                    return Err(loose());
                }
                gram[i][j] = v.clone();
                gram[j][i] = v;
            }
        }
        Ok(gram)
    }
}

/// Certifies `B C B^T` for symmetric covariances within the declared rounding bounds.
/// The rows of `B` are exact binary64 coefficients. Any premise about the discarded
/// subspace, such as being in the null space of the underlying covariance, is separate.
#[derive(Clone)]
pub struct ProjectedSpdCertificate {
    #[doc(hidden)]
    pub center: SpdCertificate,
    #[doc(hidden)]
    pub entry_radii: Vec<f64>,
    perturbation_bound: f64,
}

impl ProjectedSpdCertificate {
    /// `entry_rounding_bound` is a uniform absolute upper bound on publication
    /// rounding. Use zero for the published values themselves. If `c.exact` is
    /// false, the certificate also allows for rounding from those values to binary64.
    pub fn certify(
        c: &DenseArtifact,
        basis: &[Vec<f64>],
        entry_rounding_bound: f64,
    ) -> Result<Self, CertError> {
        require_binary64()?;
        let [n, cols] = c.shape[..] else {
            return Err(loose());
        };
        let m = basis.len();
        let admissible = |x: &f64| *x == 0. || x.is_normal();
        if m == 0
            || m > n
            || n != cols
            || n.checked_mul(n) != Some(c.data.len())
            || !entry_rounding_bound.is_finite()
            || entry_rounding_bound < 0.
            || !c.data.iter().all(admissible)
            || basis
                .iter()
                .any(|row| row.len() != n || !row.iter().all(admissible))
        {
            return Err(loose());
        }

        let mut source_radii = vec![0.; n * n];
        for (i, row) in c.data.chunks_exact(n).enumerate() {
            for (j, &v) in row.iter().enumerate() {
                if v != c.data[j * n + i] {
                    return Err(CertError::Asymmetric(format!("asymmetric at ({i}, {j})")));
                }
                source_radii[i * n + j] = if c.exact {
                    entry_rounding_bound
                } else {
                    up(entry_rounding_bound + up(2. * U * v.abs()))
                };
            }
        }

        let g = gamma(n + 8);
        let mut data = vec![0.; m * m];
        let mut entry_radii = vec![0.; m * m];
        let mut intermediate = vec![0.; n];
        let mut intermediate_radii = vec![0.; n];
        for (i, bi) in basis.iter().enumerate() {
            for (k, row) in c.data.chunks_exact(n).enumerate() {
                (intermediate[k], intermediate_radii[k]) =
                    bounded_dot(bi, row, &source_radii[k * n..][..n], g)?;
            }
            for (j, bj) in basis[..=i].iter().enumerate() {
                let (value, radius) = bounded_dot(bj, &intermediate, &intermediate_radii, g)?;
                data[i * m + j] = value;
                data[j * m + i] = value;
                entry_radii[i * m + j] = radius;
                entry_radii[j * m + i] = radius;
            }
        }

        for i in 0..m {
            let (value, radius) = (data[i * m + i], entry_radii[i * m + i]);
            if value < -radius {
                return Err(CertError::Indefinite(format!(
                    "negative projected diagonal at {i}"
                )));
            }
            if value == -radius {
                return Err(CertError::NonPositive(format!(
                    "nonpositive projected diagonal at {i}"
                )));
            }
        }
        if (0..m).any(|i| {
            let k = i * m + i;
            data[k] <= entry_radii[k]
        }) {
            return Err(CertError::Loose("projected diagonal overlaps zero".into()));
        }

        let scaled = SpdCertificate::scale(
            &DenseArtifact {
                shape: vec![m, m],
                data: data.into(),
                exact: true,
            },
            Some(&mut entry_radii),
        )?;
        for (i, &si) in scaled.scales.iter().enumerate() {
            for (j, &sj) in scaled.scales[..=i].iter().enumerate() {
                let radius = up(entry_radii[i * m + j] * (si * sj));
                entry_radii[i * m + j] = radius;
                entry_radii[j * m + i] = radius;
            }
        }
        // The radii are symmetric, so the maximum row sum bounds the spectral norm.
        let perturbation_bound = entry_radii
            .chunks_exact(m)
            .map(|row| row.iter().fold(0., |sum, radius| up(sum + radius)))
            .fold(0., f64::max);
        if !perturbation_bound.is_finite() {
            return Err(loose());
        }
        // A positive Gershgorin floor makes the factor an unshifted solve proposal only.
        let center_floor =
            scaled
                .a
                .chunks_exact(m)
                .enumerate()
                .fold(f64::INFINITY, |floor, (i, row)| {
                    let off_diagonal = row[..i]
                        .iter()
                        .chain(&row[i + 1..])
                        .fold(0., |sum, v| up(sum + v.abs()));
                    floor.min((row[i] - off_diagonal).next_down())
                });
        let floor = (center_floor - perturbation_bound).next_down();
        let center = if floor > 0. {
            let factor = Lower::factor(&scaled.a, m, scaled.band, 0.)?.map_err(|(j, _)| {
                CertError::Loose(format!("projected covariance solve failed at pivot {j}"))
            })?;
            SpdCertificate::from_trusted_parts(
                scaled.a,
                factor,
                scaled.scales,
                scaled.band,
                floor,
                true,
            )
        } else {
            Self::certify_shifted_projection(scaled, &entry_radii, perturbation_bound)?
        };
        Ok(Self {
            center,
            entry_radii,
            perturbation_bound,
        })
    }

    fn certify_shifted_projection(
        scaled: ScaledMatrix,
        entry_radii: &[f64],
        perturbation_bound: f64,
    ) -> Result<SpdCertificate, CertError> {
        let n = scaled.scales.len();
        let shift = cholesky_shift(n);
        let base_shift = up(perturbation_bound + shift);
        let unshifted = Lower::factor(&scaled.a, n, scaled.band, 0.)
            .ok()
            .and_then(Result::ok);
        let mut candidate = unshifted.as_ref().map_or(0., |factor| {
            (0..n)
                .map(|i| (factor.row(i)[i] * factor.row(i)[i]).min(scaled.a[i * n + i]))
                .fold(f64::INFINITY, f64::min)
        });
        let mut center = loop {
            if candidate <= shift {
                let mut base =
                    SpdCertificate::certify_scaled(scaled, true, Some(entry_radii), base_shift)?;
                base.floor = (base.floor - perturbation_bound).next_down();
                if base.floor <= 0. {
                    return Err(CertError::Loose(
                        "projected rounding bound exhausts the scaled eigenvalue floor".into(),
                    ));
                }
                break base;
            }
            let sigma = up(base_shift + candidate);
            if let Ok(Ok(shifted)) = Lower::factor(&scaled.a, n, scaled.band, sigma) {
                let floor = SpdCertificate::cholesky_floor(
                    &scaled.a,
                    &shifted,
                    n,
                    scaled.band,
                    sigma,
                    true,
                    scaled.norm,
                );
                let floor = (floor - perturbation_bound).next_down();
                if floor.is_finite() && floor > 0. {
                    break SpdCertificate::from_trusted_parts(
                        scaled.a,
                        shifted,
                        scaled.scales,
                        scaled.band,
                        floor,
                        true,
                    );
                }
            }
            candidate *= 0.5;
        };
        // Use the unshifted factor for accurate solve proposals.
        if let Some(factor) = unshifted {
            center.factor = factor;
        }
        Ok(center)
    }

    pub fn scales(&self) -> &[f64] {
        self.center.scales()
    }

    /// A positive lower bound for the smallest eigenvalue of the scaled true projection.
    pub fn floor(&self) -> f64 {
        self.center.floor()
    }

    /// A spectral-norm upper bound on the error in the scaled projection.
    pub fn perturbation_bound(&self) -> f64 {
        self.perturbation_bound
    }

    /// Encloses the inverse-covariance Gram matrix for columns and absolute
    /// radii supplied in scaled projected coordinates `S B x`.
    pub fn gram_scaled(
        &self,
        columns: &[Vec<f64>],
        radii: &[Vec<f64>],
    ) -> Result<Vec<Vec<Interval>>, CertError> {
        require_binary64()?;
        self.center
            .gram_with_covariance_radii(columns, radii, Some(&self.entry_radii))
    }

    /// Encloses `v^T y` for a candidate discarded direction `v`. The radii bound
    /// rounding of the data `y` independently of covariance rounding. An interval
    /// excluding zero certifies a nonzero contrast for this direction.
    pub fn null_contrast(
        direction: &[f64],
        values: &[f64],
        value_radii: &[f64],
    ) -> Result<Interval, CertError> {
        if direction.is_empty()
            || direction.len() != values.len()
            || values.len() != value_radii.len()
        {
            return Err(loose());
        }
        let mut center = Q::zero();
        let mut radius = Q::zero();
        for ((&v, &y), &r) in direction.iter().zip(values).zip(value_radii) {
            if r < 0. {
                return Err(loose());
            }
            let v = q(v)?;
            center += &v * q(y)?;
            radius += v.abs() * q(r)?;
        }
        Ok(Interval::new(&center - &radius, center + radius))
    }
}

fn weighted_radius(weights: &[f64], radii: &[f64], g: f64) -> f64 {
    let sum = weights.iter().zip(radii).map(|(w, r)| w.abs() * r).sum();
    abs_upper(sum, g, weights.len())
}

fn bounded_dot(
    weights: &[f64],
    centers: &[f64],
    radii: &[f64],
    g: f64,
) -> Result<(f64, f64), CertError> {
    let (value, error) = dot_estimate(weights, centers, g);
    if value == 0.
        && weights
            .iter()
            .zip(centers)
            .zip(radii)
            .all(|((&w, &c), &r)| w == 0. || (c == 0. && r == 0.))
    {
        return Ok((0., 0.));
    }
    let radius = up(error + weighted_radius(weights, radii, g));
    if value.is_finite() && radius.is_finite() {
        Ok((value, radius))
    } else {
        Err(loose())
    }
}

fn abs_upper(s: f64, g: f64, n: usize) -> f64 {
    up(up(s + up((n + 8) as f64 * ETA)) / (1. - g).next_down())
}
fn dot_error(s: f64, g: f64, n: usize) -> f64 {
    up(up(g * abs_upper(s, g, n)) + up((n + 8) as f64 * ETA))
}
fn dot_estimate(a: &[f64], b: &[f64], g: f64) -> (f64, f64) {
    let sum = a.iter().zip(b).map(|(x, y)| (x * y).abs()).sum();
    (dot(a, b), dot_error(sum, g, a.len()))
}
fn dot_box(a: &[f64], b: &[f64], g: f64) -> Result<Interval, CertError> {
    let v = q(dot(a, b))?;
    let sum = a.iter().zip(b).map(|(x, y)| (x * y).abs()).sum();
    let r = q(dot_error(sum, g, a.len()))?;
    Ok(Interval::new(&v - &r, v + r))
}
