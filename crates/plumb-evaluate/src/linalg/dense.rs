use super::validated::CertError;

#[inline]
pub(super) fn dot(x: &[f64], y: &[f64]) -> f64 {
    debug_assert_eq!(x.len(), y.len());
    let mut lanes = [0.; 4];
    let (xs, xt) = x.as_chunks::<4>();
    let (ys, yt) = y.as_chunks::<4>();
    for (a, b) in xs.iter().zip(ys) {
        for k in 0..4 {
            lanes[k] += a[k] * b[k];
        }
    }
    let mut sum = (lanes[0] + lanes[1]) + (lanes[2] + lanes[3]);
    for (&a, &b) in xt.iter().zip(yt) {
        sum += a * b;
    }
    sum
}

#[derive(Clone)]
#[doc(hidden)]
pub struct Lower {
    data: Vec<f64>,
    n: usize,
    first: Vec<usize>,
}

impl Lower {
    pub(super) fn from_packed(n: usize, band: usize, data: Vec<f64>) -> Option<Self> {
        if data.len() != n.checked_mul(n.checked_add(1)?)? / 2
            || data.iter().any(|v| !v.is_finite())
        {
            return None;
        }
        let first = (0..n)
            .map(|i| {
                let lo = i.saturating_sub(band);
                (lo..=i)
                    .find(|&j| data[Self::start(i) + j] != 0.)
                    .unwrap_or(i)
            })
            .collect();
        Some(Self { n, first, data })
    }
    pub(super) fn packed(&self) -> &[f64] {
        &self.data
    }
    fn start(i: usize) -> usize {
        i * (i + 1) / 2
    }
    pub fn row(&self, i: usize) -> &[f64] {
        &self.data[Self::start(i)..Self::start(i + 1)]
    }
    pub fn factor(
        a: &[f64],
        n: usize,
        band: usize,
        sigma: f64,
    ) -> Result<Result<Self, (usize, Vec<f64>)>, CertError> {
        let mut f = Self {
            data: vec![0.; Self::start(n)],
            n,
            first: (0..n)
                .map(|i| {
                    (i.saturating_sub(band)..=i)
                        .find(|&j| a[i * n + j] != 0.)
                        .unwrap_or(i)
                })
                .collect(),
        };
        // Each panel reuses the same columns across the remaining row blocks.
        for panel in (0..n).step_by(32) {
            let end = (panel + 32).min(n);
            for i in panel..(end + band).min(n) {
                let lo = f.first[i];
                for j in panel.max(lo)..end.min(i + 1) {
                    let aij = a[i * n + j] - if i == j { sigma } else { 0. };
                    let first = lo.max(f.first[j]);
                    let t = aij - dot(&f.row(i)[first..j], &f.row(j)[first..j]);
                    if !t.is_finite() {
                        return Err(CertError::Loose("nonfinite Cholesky update".into()));
                    }
                    if i == j && t <= 0. {
                        let mut x = vec![0.; i + 1];
                        x[i] = 1.;
                        for k in (0..i).rev() {
                            let v = -x[k + 1..]
                                .iter()
                                .enumerate()
                                .map(|(j, v)| f.row(k + 1 + j)[k] * v)
                                .sum::<f64>()
                                / f.row(k)[k];
                            x[k] = v;
                        }
                        return Ok(Err((i, x)));
                    }
                    let v = if i == j { t.sqrt() } else { t / f.row(j)[j] };
                    // Keep every nonzero factor product in the normal arithmetic regime of Theorem 10.3.
                    if !v.is_finite()
                        || (v != 0. && v.abs() < f64::from_bits(623u64 << 52))
                        || (v == 0. && t != 0.)
                    {
                        return Err(CertError::Loose(
                            "factor exceeds certified arithmetic range".into(),
                        ));
                    }
                    f.data[Self::start(i) + j] = v;
                }
            }
        }
        Ok(Ok(f))
    }

    pub fn solve<const K: usize>(&self, b: &[Vec<f64>]) -> Vec<[f64; K]> {
        let mut x = vec![[0.; K]; self.n];
        for i in 0..self.n {
            let (prior, current) = x.split_at_mut(i);
            let mut sum = [0.; K];
            let first = self.first[i];
            for (z, &l) in prior[first..].iter().zip(&self.row(i)[first..i]) {
                for k in 0..K {
                    sum[k] += l * z[k];
                }
            }
            for (k, col) in b.iter().enumerate() {
                current[0][k] = (col[i] - sum[k]) / self.row(i)[i];
            }
        }
        for i in (0..self.n).rev() {
            for v in &mut x[i] {
                *v /= self.row(i)[i];
            }
            let vals = x[i];
            if vals.iter().all(|v| *v == 0.) {
                continue;
            }
            let first = self.first[i];
            for (z, &l) in x[first..i].iter_mut().zip(&self.row(i)[first..i]) {
                for k in 0..K {
                    z[k] -= l * vals[k];
                }
            }
        }
        x
    }
}
