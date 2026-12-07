use super::*;
use crate::domain::data::DenseArtifact;
use crate::evaluate::linalg::{EXACT_LDLT_MAX_N, SpdCertificate};
use sha2::{Digest, Sha256};
use std::sync::Arc;
use validated::{Factor, floats, loose};

#[derive(Clone)]
enum MatrixData {
    Exact(Arc<Matrix>),
    Dense(Arc<DenseArtifact>),
}

#[derive(Clone)]
#[doc(hidden)]
pub struct PrecisionNoise {
    matrix: MatrixData,
    slopes: Vec<Q>,
    normalization: Q,
}

impl PrecisionNoise {
    pub(super) fn exact(matrix: Matrix, n: usize, normalization: Q) -> Self {
        Self {
            matrix: MatrixData::Exact(Arc::new(matrix)),
            slopes: vec![q_one(); n],
            normalization,
        }
    }

    pub(super) fn dense(matrix: Arc<DenseArtifact>, n: usize, normalization: Q) -> Self {
        Self {
            matrix: MatrixData::Dense(matrix),
            slopes: vec![q_one(); n],
            normalization,
        }
    }

    pub(super) fn rescale(&mut self, slopes: &[Q]) -> Run<()> {
        if slopes.iter().any(Q::is_zero) {
            return Err(non_spd(
                "a zero transform slope makes the Gaussian noise singular",
            ));
        }
        for (a, b) in self.slopes.iter_mut().zip(slopes) {
            *a *= b;
        }
        Ok(())
    }

    pub(super) fn receipt_identity(&self, sha: &str, unit: &str, selected: &[usize]) -> String {
        let mut hash = Sha256::new();
        hash.update(b"plumb.precision/1\n");
        hash.update(format!(
            "{sha}\n{unit}\n{}\n",
            q_canonical(&self.normalization)
        ));
        for &i in selected {
            hash.update(format!("{i}:{}\n", q_canonical(&self.slopes[i])));
        }
        format!("{:x}", hash.finalize())
    }

    pub(super) fn factor(
        &self,
        memo: &CertificateSession,
        selected: &[usize],
        sha: &str,
    ) -> Run<PrecisionFactor> {
        if selected.is_empty() {
            return Err(Halt::Unresolved("empty covariance block".into()));
        }
        let n = self.slopes.len();
        let missing: Vec<_> = (0..n)
            .filter(|i| selected.binary_search(i).is_err())
            .collect();
        let metric = match &self.matrix {
            MatrixData::Exact(m) if n <= EXACT_LDLT_MAX_N => {
                let full = exact_factor(m)?;
                if missing.is_empty() && selected.iter().copied().eq(0..n) {
                    DirectMetric::Exact(full)
                } else {
                    // Masked rows are marginalized by the Schur complement of P.
                    let marginal = exact_marginal(m, selected, &missing)?;
                    DirectMetric::Exact(exact_factor(&marginal)?)
                }
            }
            _ => {
                let converted;
                let (data, key) = match &self.matrix {
                    MatrixData::Exact(m) => {
                        converted = floats(m)?;
                        (&converted, None)
                    }
                    MatrixData::Dense(data) => (data.as_ref(), data.exact.then_some(sha)),
                };
                let full = memo.certify(data, key, &(0..n).collect::<Vec<_>>(), data)?;
                let eliminated = if missing.is_empty() {
                    None
                } else {
                    let block = DenseArtifact {
                        shape: vec![missing.len(); 2],
                        data: missing
                            .iter()
                            .flat_map(|&i| missing.iter().map(move |&j| data.data[i * n + j]))
                            .collect(),
                        exact: data.exact,
                    };
                    Some(memo.certify(data, key, &missing, &block)?)
                };
                DirectMetric::Dense {
                    full,
                    eliminated,
                    missing,
                }
            }
        };
        Ok(PrecisionFactor {
            metric,
            selected: selected.to_vec(),
            slopes: selected.iter().map(|&i| self.slopes[i].clone()).collect(),
            normalization: self.normalization.clone(),
        })
    }

    // Covariance coordinates are needed for stacking and explicitly correlated data.
    pub(super) fn covariance(&self, selected: &[usize], scale: &Q, sha: &str) -> Run<CovSandwich> {
        if selected.is_empty() {
            return Err(Halt::Unresolved("empty covariance block".into()));
        }
        if selected.len() > EXACT_LDLT_MAX_N {
            return Err(Halt::Unresolved(
                "this operation requires a covariance block beyond the precision conversion limit"
                    .into(),
            ));
        }
        let scale = scale / &self.normalization;
        let n = self.slopes.len();
        let all: Vec<_> = (0..n).collect();
        let memo = CertificateSession::default();
        let inverse = match &self.matrix {
            MatrixData::Exact(m) => Factor::from_noise(
                &memo,
                &Noise::Cov(CovSandwich::exact(m.as_ref().clone()), String::new()),
                &all,
            )?,
            MatrixData::Dense(m) => {
                Factor::from_noise(&memo, &Noise::Dense(m.clone(), sha.into()), &all)?
            }
        };
        let cols: Vec<_> = selected
            .iter()
            .map(|&i| {
                let mut col = vec![Real::int(0); n];
                col[i] = Real::Exact(self.slopes[i].clone());
                col
            })
            .collect();
        let gram = inverse.gram(&cols)?;
        // A diagonal row-sum envelope dominates every symmetric entry perturbation.
        let mut center: Matrix = gram
            .iter()
            .map(|row| {
                row.iter()
                    .map(|v| (&v.lo + &v.hi) * &scale / q_int(2))
                    .collect()
            })
            .collect();
        let mut upper = center.clone();
        for (i, row) in gram.iter().enumerate() {
            let radius = row.iter().map(Interval::width).sum::<Q>() * &scale / q_int(2);
            center[i][i] -= &radius;
            upper[i][i] += radius;
        }
        let hi = (center != upper).then_some(upper);
        Ok(CovSandwich { lo: center, hi })
    }
}

fn non_spd(detail: &str) -> Halt {
    Halt::Blocked(
        RefusalReason::NonPositiveDefiniteCovariance,
        None,
        detail.into(),
    )
}

fn exact_factor(matrix: &Matrix) -> Run<Ldlt> {
    ldlt_factor(matrix)
        .map(|(l, d)| Ldlt { l, d })
        .ok_or_else(|| non_spd("precision matrix must be symmetric positive definite"))
}

fn exact_marginal(matrix: &Matrix, selected: &[usize], missing: &[usize]) -> Run<Matrix> {
    let submatrix = |rows: &[usize], cols: &[usize]| {
        rows.iter()
            .map(|&i| cols.iter().map(|&j| matrix[i][j].clone()).collect())
            .collect()
    };
    let mut result = submatrix(selected, selected);
    if missing.is_empty() {
        return Ok(result);
    }
    let dropped = exact_factor(&submatrix(missing, missing))?;
    let cols: Vec<Vec<_>> = selected
        .iter()
        .map(|&i| {
            missing
                .iter()
                .map(|&j| Real::Exact(matrix[j][i].clone()))
                .collect()
        })
        .collect();
    for (i, row) in result.iter_mut().enumerate() {
        for (j, v) in row.iter_mut().enumerate() {
            *v -= dropped
                .bilin(&cols[i], &cols[j])
                .exact()
                .expect("rational Schur complement");
        }
    }
    Ok(result)
}

enum DirectMetric {
    Exact(Ldlt),
    Dense {
        full: Arc<SpdCertificate>,
        eliminated: Option<Arc<SpdCertificate>>,
        missing: Vec<usize>,
    },
}

pub(super) struct PrecisionFactor {
    metric: DirectMetric,
    selected: Vec<usize>,
    slopes: Vec<Q>,
    normalization: Q,
}

impl PrecisionFactor {
    pub(super) fn gram(&self, columns: &[Vec<Real>]) -> Run<Vec<Vec<Interval>>> {
        let mut gram = self.raw_gram(columns)?;
        if !self.normalization.is_one() {
            let unit = Interval::point(self.normalization.clone());
            for entry in gram.iter_mut().flatten() {
                *entry = entry.mul(&unit);
            }
        }
        Ok(gram)
    }

    fn raw_gram(&self, columns: &[Vec<Real>]) -> Run<Vec<Vec<Interval>>> {
        if columns.iter().any(|col| col.len() != self.selected.len()) {
            return Err(loose());
        }
        let mut columns: Vec<Vec<_>> = columns
            .iter()
            .map(|col| {
                col.iter()
                    .zip(&self.slopes)
                    .map(|(v, slope)| v.unscale(slope).expect("nonzero transform slope").iv())
                    .collect()
            })
            .collect();
        let (weights, dropped) = match &self.metric {
            DirectMetric::Exact(f) => {
                let whitened: Vec<Vec<_>> = columns
                    .iter()
                    .map(|col| {
                        f.d.iter()
                            .enumerate()
                            .map(|(j, _)| {
                                col.iter().zip(&f.l).skip(j).fold(
                                    Interval::from_int(0),
                                    |sum, (x, row)| {
                                        sum.add(&x.mul(&Interval::point(row[j].clone())))
                                    },
                                )
                            })
                            .collect()
                    })
                    .collect();
                return Ok(symmetric_gram(columns.len(), |i, j| {
                    whitened[i].iter().zip(&whitened[j]).zip(&f.d).fold(
                        Interval::from_int(0),
                        |sum, ((a, b), d)| {
                            let product = if i == j { a.sq() } else { a.mul(b) };
                            sum.add(&product.mul(&Interval::point(d.clone())))
                        },
                    )
                }));
            }
            DirectMetric::Dense {
                full,
                eliminated,
                missing,
            } => {
                let mut products = Vec::with_capacity(columns.len());
                let mut cross = Vec::with_capacity(columns.len());
                for col in &mut columns {
                    let mut scaled = vec![Interval::from_int(0); full.scales().len()];
                    for (&i, v) in self.selected.iter().zip(col.iter()) {
                        let inverse = Q::from_float(full.scales()[i]).ok_or_else(loose)?.recip();
                        scaled[i] = v.mul(&Interval::point(inverse));
                    }
                    let (mid, rad) = interval_coordinates(&scaled)?;
                    let weighted = full.direct_product_scaled(&mid, &rad)?;
                    if let Some(block) = eliminated {
                        let projected: Vec<_> = missing
                            .iter()
                            .zip(block.scales())
                            .map(|(&i, &scale)| {
                                let ratio = Q::from_float(scale).ok_or_else(loose)?
                                    / Q::from_float(full.scales()[i]).ok_or_else(loose)?;
                                Ok(weighted[i].mul(&Interval::point(ratio)))
                            })
                            .collect::<Run<_>>()?;
                        cross.push(interval_coordinates(&projected)?);
                    }
                    *col = scaled;
                    products.push(weighted);
                }
                let correction = if let Some(block) = eliminated {
                    let (mid, rad): (Vec<_>, Vec<_>) = cross.into_iter().unzip();
                    Some(block.gram_scaled(&mid, &rad)?)
                } else {
                    None
                };
                (products, correction)
            }
        };
        Ok(symmetric_gram(columns.len(), |i, j| {
            let mut v = columns[i]
                .iter()
                .zip(&weights[j])
                .fold(Interval::from_int(0), |sum, (a, b)| sum.add(&a.mul(b)));
            if let Some(correction) = &dropped {
                v = v.sub(&correction[i][j]);
            }
            if i == j {
                v.lo = v.lo.max(q_zero());
            }
            v
        }))
    }
}

fn interval_coordinates(values: &[Interval]) -> Run<(Vec<f64>, Vec<f64>)> {
    values
        .iter()
        .map(|v| {
            let mid = ((&v.lo + &v.hi) / q_int(2)).to_f64().ok_or_else(loose)?;
            let center = Q::from_float(mid).ok_or_else(loose)?;
            let radius = (&center - &v.lo).max(&v.hi - &center);
            let rad = if radius.is_zero() {
                0.
            } else {
                radius.to_f64().ok_or_else(loose)?.next_up()
            };
            Ok((mid, rad))
        })
        .collect()
}

fn symmetric_gram(n: usize, entry: impl Fn(usize, usize) -> Interval) -> Vec<Vec<Interval>> {
    let mut result = vec![vec![Interval::from_int(0); n]; n];
    for i in 0..n {
        let (previous, current) = result.split_at_mut(i);
        let row = &mut current[0];
        row[i] = entry(i, i);
        for (j, (cell, other_row)) in row.iter_mut().zip(previous).enumerate() {
            let value = entry(i, j);
            *cell = value.clone();
            other_row[i] = value;
        }
    }
    result
}
