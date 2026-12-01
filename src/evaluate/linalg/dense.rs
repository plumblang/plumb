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
pub(crate) struct Lower {
    data: Vec<f64>,
    n: usize,
    band: usize,
}

impl Lower {
    pub(super) fn from_packed(n: usize, band: usize, data: Vec<f64>) -> Option<Self> {
        (data.len() == n.checked_mul(n.checked_add(1)?)? / 2 && data.iter().all(|v| v.is_finite()))
            .then_some(Self { n, band, data })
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
            band,
        };
        // Each panel reuses the same columns across the remaining row blocks.
        for panel in (0..n).step_by(32) {
            let end = (panel + 32).min(n);
            for i in panel..(end + band).min(n) {
                let lo = i.saturating_sub(band);
                for j in panel.max(lo)..end.min(i + 1) {
                    let aij = a[i * n + j] - if i == j { sigma } else { 0. };
                    let t = aij - dot(&f.row(i)[lo..j], &f.row(j)[lo..j]);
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

    pub fn solve(&self, b: &[f64]) -> Vec<f64> {
        let mut x = b.to_vec();
        for i in 0..self.n {
            let lo = i.saturating_sub(self.band);
            x[i] = (x[i] - dot(&self.row(i)[lo..i], &x[lo..i])) / self.row(i)[i];
        }
        for i in (0..self.n).rev() {
            let hi = (i + self.band + 1).min(self.n);
            let mut lanes = [0.; 4];
            for (offset, &v) in x[i + 1..hi].iter().enumerate() {
                lanes[offset % 4] += self.row(i + 1 + offset)[i] * v;
            }
            let sum = (lanes[0] + lanes[1]) + (lanes[2] + lanes[3]);
            x[i] = (x[i] - sum) / self.row(i)[i];
        }
        x
    }
}
