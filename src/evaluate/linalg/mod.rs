mod session;
pub use session::{CertificateMemo, CertificateSession, SpdKey};
mod dense;
pub mod small;
mod validated;

pub use validated::{CertError, SpdCertificate};
pub const EXACT_LDLT_MAX_N: usize = 64;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        domain::data::DenseArtifact,
        evaluate::num::{ldlt_chi2, q_int},
    };
    #[test]
    fn validated_gram_contains_exact_quadratics() {
        let mut seed = 153u32;
        let mut draw = || {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            (seed % 7) as i64 - 3
        };
        for n in [1, 3, 6, 11, 18, 32, 64] {
            let mut m = vec![vec![0i64; n]; n];
            for i in 0..n {
                let (before, after) = m.split_at_mut(i);
                for (j, row) in before.iter_mut().enumerate() {
                    let v = draw();
                    after[0][j] = v;
                    row[i] = v;
                }
            }
            for (i, row) in m.iter_mut().enumerate() {
                row[i] = row.iter().map(|v| v.abs()).sum::<i64>() + 4;
            }
            let c = DenseArtifact {
                shape: vec![n, n],
                data: m.iter().flatten().map(|v| *v as f64).collect(),
                exact: true,
            };
            let x: Vec<_> = (0..n).map(|_| draw()).collect();
            let exact = ldlt_chi2(
                &m.iter()
                    .map(|r| r.iter().map(|v| q_int(*v as i128)).collect())
                    .collect::<Vec<_>>(),
                &x.iter().map(|v| q_int(*v as i128)).collect::<Vec<_>>(),
            )
            .unwrap();
            let cert = SpdCertificate::certify(&c).unwrap();
            let gram = cert
                .gram_scaled(
                    &[x.iter()
                        .zip(cert.scales())
                        .map(|(x, s)| *x as f64 * s)
                        .collect()],
                    &[vec![0.; n]],
                )
                .unwrap();
            assert!(gram[0][0].lo <= exact && gram[0][0].hi >= exact);
        }
    }
    #[test]
    fn refuses_indefinite_and_unresolved_pivots() {
        let certify = |c: f64| {
            SpdCertificate::certify(&DenseArtifact {
                shape: vec![2, 2],
                data: vec![1., c, c, 1.].into(),
                exact: true,
            })
        };
        assert!(matches!(certify(2.), Err(CertError::NonPositive(_))));
        assert!(matches!(
            certify(1. - f64::EPSILON),
            Err(CertError::Loose(_))
        ));
        let n = 512;
        let mut data = vec![0.; n * n];
        for i in 0..n {
            data[i * n + i] = 2.;
            if i > 0 {
                data[i * n + i - 1] = 0.1;
                data[(i - 1) * n + i] = 0.1;
            }
        }
        SpdCertificate::certify(&DenseArtifact {
            shape: vec![n, n],
            data: data.clone().into(),
            exact: true,
        })
        .unwrap();
        // Two almost collinear rows with a condition number near 10^10.
        data[0] = 1.;
        data[n + 1] = 1.;
        data[1] = 1. - 1.8e-10;
        data[n] = data[1];
        data[2 * n + 1] = 0.;
        data[n + 2] = 0.;
        assert!(matches!(
            SpdCertificate::certify(&DenseArtifact {
                shape: vec![n, n],
                data: data.into(),
                exact: true
            }),
            Err(CertError::Loose(_))
        ));
    }
}
