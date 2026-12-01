use super::dense::{Lower, dot};
use crate::domain::data::DenseArtifact;
use crate::evaluate::num::{Interval, Q};
use num_traits::{Signed, Zero};
use std::hint::black_box;

const U: f64 = f64::EPSILON / 2.;
const ETA: f64 = f64::from_bits(1);

#[derive(Debug)]
pub enum CertError {
    NonPositive(String),
    Loose(String),
}

fn loose() -> CertError {
    CertError::Loose("bound exceeds certified binary64 range".into())
}
fn q(x: f64) -> Result<Q, CertError> {
    Q::from_float(x).ok_or_else(loose)
}
fn up(x: f64) -> f64 {
    x.next_up()
}
fn gamma(n: usize) -> f64 {
    let nu = n as f64 * U;
    up(nu / (1. - nu))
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

struct ScaledMatrix {
    a: Vec<f64>,
    scales: Vec<f64>,
    band: usize,
    norm: f64,
}
#[derive(Clone)]
pub struct SpdCertificate {
    pub(super) memo_key: Option<String>,
    a: Vec<f64>,
    factor: Lower,
    scales: Vec<f64>,
    band: usize,
    floor: f64,
    exact: bool,
}

impl SpdCertificate {
    fn scale(c: &DenseArtifact) -> Result<ScaledMatrix, CertError> {
        if !binary64_round_to_nearest() {
            return Err(CertError::Loose(
                "host arithmetic is not IEEE binary64 round-to-nearest".into(),
            ));
        }
        let [n, m] = c.shape[..] else {
            return Err(loose());
        };
        if n == 0 || m != n || n.checked_mul(n) != Some(c.data.len()) {
            return Err(loose());
        }
        let mut scales = Vec::with_capacity(n);
        for i in 0..n {
            let d = c.data[i * n + i];
            if d <= 0. {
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
                if v.to_bits() != c.data[j * n + i].to_bits() {
                    return Err(CertError::NonPositive(format!("asymmetric at ({i}, {j})")));
                }
                if v == 0. {
                    continue;
                }
                let t = v * scales[i];
                let w = t * scales[j];
                if !t.is_normal() || !w.is_normal() || w.abs() < f64::from_bits(623u64 << 52) {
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
    pub fn certify(c: &DenseArtifact) -> Result<Self, CertError> {
        let ScaledMatrix {
            a,
            scales,
            band,
            norm,
        } = Self::scale(c)?;
        let n = scales.len();
        let g = gamma(n + 1);
        let sigma = 8. * n as f64 * g + 8. * U;
        let factor = match Lower::factor(&a, n, band, sigma)? {
            Ok(f) => f,
            Err((j, x)) => {
                // A failed pivot of the shifted matrix alone says nothing about the unshifted one.
                let g = gamma(x.len() + 8);
                let mut score = Interval::from_int(0);
                for (i, &xi) in x.iter().enumerate() {
                    let row = &a[i * n..i * n + x.len()];
                    let mut ax = dot_box(row, &x, g)?;
                    if !c.exact {
                        let abs = row.iter().zip(&x).map(|(a, b)| (a * b).abs()).sum();
                        let rounding = q(up(2. * U * abs_upper(abs, g, x.len())))?;
                        ax.lo -= &rounding;
                        ax.hi += rounding;
                    }
                    score = score.add(&Interval::point(q(xi)?).mul(&ax));
                }
                return Err(if score.hi.is_negative() {
                    CertError::NonPositive(format!("negative quadratic witness at pivot {j}"))
                } else {
                    CertError::Loose(format!(
                        "scaled lambda_min below shift {sigma} at pivot {j}"
                    ))
                });
            }
        };
        Self::with_floor(a, factor, scales, band, sigma, c.exact, norm)
    }

    fn with_floor(
        a: Vec<f64>,
        factor: Lower,
        scales: Vec<f64>,
        band: usize,
        sigma: f64,
        exact: bool,
        norm: f64,
    ) -> Result<Self, CertError> {
        let n = scales.len();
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
        if q(floor)? <= Q::zero() {
            return Err(CertError::Loose(
                "scaled lambda_min floor is not positive".into(),
            ));
        }
        Ok(Self::from_trusted_parts(
            a, factor, scales, band, floor, exact,
        ))
    }

    pub(crate) fn from_trusted_parts(
        a: Vec<f64>,
        factor: Lower,
        scales: Vec<f64>,
        band: usize,
        floor: f64,
        exact: bool,
    ) -> Self {
        Self {
            memo_key: None,
            a,
            factor,
            scales,
            band,
            floor,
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
    pub fn sigma(&self) -> f64 {
        let n = self.scales.len();
        8. * n as f64 * gamma(n + 1) + 8. * U
    }
    pub(crate) fn packed(&self) -> &[f64] {
        self.factor.packed()
    }
    pub(crate) fn restore(
        c: &DenseArtifact,
        exponents: &[i16],
        sigma: f64,
        floor: f64,
        packed: Vec<f64>,
    ) -> Option<Self> {
        let ScaledMatrix {
            a, scales, band, ..
        } = Self::scale(c).ok()?;
        let n = scales.len();
        if !floor.is_finite()
            || floor <= 0.
            || floor > sigma
            || sigma != 8. * n as f64 * gamma(n + 1) + 8. * U
            || !scales
                .iter()
                .map(|s| ((s.to_bits() >> 52) as i16) - 1023)
                .eq(exponents.iter().copied())
        {
            return None;
        }
        Some(Self::from_trusted_parts(
            a,
            Lower::from_packed(n, band, packed)?,
            scales,
            band,
            floor,
            c.exact,
        ))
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

    /// Columns and absolute radii are in scaled coordinates S*x.
    pub fn gram_scaled(
        &self,
        columns: &[Vec<f64>],
        radii: &[Vec<f64>],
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
        let du = if self.exact { 0. } else { 2. * U };
        let mut proposals = Vec::new();
        for (x, rx) in columns.iter().zip(radii) {
            let z = self.factor.solve(x);
            let za = z.iter().map(|v| v.abs()).collect::<Vec<_>>();
            let mut rho = Vec::with_capacity(n);
            let mut dr = Vec::with_capacity(n);
            let mut norm2 = 0.;
            for i in 0..n {
                let lo = i.saturating_sub(self.band);
                let hi = (i + self.band + 1).min(n);
                let row = &self.a[i * n + lo..i * n + hi];
                let val = dot(row, &z[lo..hi]);
                let abs = row
                    .iter()
                    .zip(&za[lo..hi])
                    .map(|(a, z)| a.abs() * z)
                    .sum::<f64>();
                let rv = x[i] - val;
                let err = up(up(dot_error(abs, g, n) + up(du * abs_upper(abs, g, n)))
                    + up(rx[i] + up(2. * U * rv.abs() + ETA)));
                let bound = up(rv.abs() + err);
                norm2 = up(norm2 + up(bound * bound));
                rho.push(rv);
                dr.push(err);
            }
            if !norm2.is_finite() {
                return Err(loose());
            }
            proposals.push((z, za, rho, dr, up(norm2.sqrt())));
        }
        let zero: Vec<_> = columns
            .iter()
            .zip(radii)
            .map(|(c, r)| c.iter().chain(r).all(|v| *v == 0.))
            .collect();
        let k = columns.len();
        let mut gram = vec![vec![Interval::from_int(0); k]; k];
        for (i, _) in columns.iter().enumerate() {
            for (j, _) in columns[..=i].iter().enumerate() {
                if zero[i] || zero[j] {
                    continue;
                }
                let enclose = |i: usize, j: usize| -> Result<Interval, CertError> {
                    let (zi, azi, ri, di, ni) = &proposals[i];
                    let (zj, azj, _, _, nj) = &proposals[j];
                    let first = dot_box(zi, &columns[j], g)?;
                    let second = dot_box(ri, zj, g)?;
                    let rad = q(abs_upper(dot(azi, &radii[j]), g, n))?
                        + q(abs_upper(dot(di, azj), g, n))?;
                    let remainder = q(*ni)? * q(*nj)? / q(self.floor)?;
                    let center = first.add(&second);
                    Ok(Interval::new(
                        center.lo - &rad - if i == j { Q::zero() } else { remainder.clone() },
                        center.hi + rad + remainder,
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

fn abs_upper(s: f64, g: f64, n: usize) -> f64 {
    up(up(s + up((n + 8) as f64 * ETA)) / (1. - g).next_down())
}
fn dot_error(s: f64, g: f64, n: usize) -> f64 {
    up(up(g * abs_upper(s, g, n)) + up((n + 8) as f64 * ETA))
}
fn dot_box(a: &[f64], b: &[f64], g: f64) -> Result<Interval, CertError> {
    let v = q(dot(a, b))?;
    let sum = a.iter().zip(b).map(|(x, y)| (x * y).abs()).sum();
    let r = q(dot_error(sum, g, a.len()))?;
    Ok(Interval::new(&v - &r, v + r))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn insufficient_shift_has_no_certified_floor() {
        let a = vec![1.];
        let f = Lower::factor(&a, 1, 0, 0.).unwrap().ok().unwrap();
        assert!(matches!(
            SpdCertificate::with_floor(a, f, vec![1.], 0, 0., true, 1.),
            Err(CertError::Loose(_))
        ));
    }
}
