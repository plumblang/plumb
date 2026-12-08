mod tests {
    use num_traits::Signed;
    use plumb::domain::data::DenseArtifact;
    use plumb::evaluate::linalg::dense::Lower;
    use plumb::evaluate::linalg::validated::*;
    use plumb::evaluate::num::Interval;
    use plumb::evaluate::num::Q;
    use plumb::evaluate::num::q_int;

    fn dense(n: usize, data: Vec<f64>) -> DenseArtifact {
        DenseArtifact {
            shape: vec![n, n],
            data: data.into(),
            exact: true,
        }
    }

    fn enclose_tightly(interval: &Interval, exact: &Q, width: f64) {
        assert!(
            &interval.lo <= exact && exact <= &interval.hi,
            "{interval:?} misses {exact}"
        );
        assert!(
            &interval.hi - &interval.lo < q(width).unwrap(),
            "{interval:?} is too wide"
        );
    }

    #[test]
    fn insufficient_shift_has_no_certified_floor() {
        let a = vec![1.];
        let f = Lower::factor(&a, 1, 0, 0.).unwrap().ok().unwrap();
        assert!(matches!(
            SpdCertificate::with_floor(a, f, vec![1.], 0, 0., true, 1.),
            Err(CertError::Loose(_))
        ));
    }

    fn equicorrelated(n: usize, rho: f64) -> DenseArtifact {
        dense(
            n,
            (0..n * n)
                .map(|k| if k % (n + 1) == 0 { 1. } else { rho })
                .collect(),
        )
    }

    #[test]
    fn spectral_floor_stays_below_the_smallest_eigenvalue() {
        // (1 - rho) I + rho 11^T has smallest eigenvalue 1 - rho.
        for (n, rho) in [
            (40, 0.875),
            (136, 0.875),
            (40, 1. - 2f64.powi(-30)),
            (3, 0.),
        ] {
            let cert = SpdCertificate::certify(&equicorrelated(n, rho)).unwrap();
            let floor = cert.spectral_floor();
            assert!(
                cert.floor() <= floor && floor <= 1. - rho,
                "{n} {rho} {floor}"
            );
            assert!(floor > (1. - rho) / 16., "{n} {rho} {floor}");
        }
        // Two copies of the same correlated pair give a doubled smallest eigenvalue 1/8.
        let doubled = dense(
            4,
            vec![
                1., 0.875, 0., 0., 0.875, 1., 0., 0., 0., 0., 1., 0.875, 0., 0., 0.875, 1.,
            ],
        );
        let floor = SpdCertificate::certify(&doubled).unwrap().spectral_floor();
        assert!(floor <= 0.125 && floor > 0.125 / 16., "{floor}");
        assert!(matches!(
            SpdCertificate::certify(&equicorrelated(2, 2.)),
            Err(CertError::Indefinite(_))
        ));
    }

    #[test]
    fn interval_residuals_keep_a_correlated_gram_tight() {
        let (n, rho) = (136, 0.875);
        let cert = SpdCertificate::certify(&equicorrelated(n, rho)).unwrap();
        let center: Vec<f64> = (0..n).map(|i| if i % 3 == 0 { 1. } else { -0.5 }).collect();
        let radius = 2f64.powi(-18);
        let gram = cert
            .gram_scaled(std::slice::from_ref(&center), &[vec![radius; n]])
            .unwrap();
        // P^{-1} = (I - rho / (1 - rho + n rho) 11^T) / (1 - rho).
        let chi2 = |x: &[f64]| {
            let x: Vec<Q> = x.iter().map(|v| q(*v).unwrap()).collect();
            let rho = q(rho).unwrap();
            let sum: Q = x.iter().sum();
            let norm: Q = x.iter().map(|v| v * v).sum();
            let one = q_int(1);
            let denominator = &one - &rho + q_int(n as i128) * &rho;
            (norm - &rho / denominator * &sum * &sum) / (one - rho)
        };
        let corners = [
            center.clone(),
            center.iter().map(|v| v + radius).collect(),
            center.iter().map(|v| v - radius.copysign(*v)).collect(),
        ];
        for corner in &corners {
            enclose_tightly(&gram[0][0], &chi2(corner), 0.05);
        }
    }

    #[test]
    fn projects_rounded_rank_183_covariance() {
        let n = 255;
        let pairs = 72;
        let m = n - pairs;
        let group = |i: usize| if i < 2 * pairs { i / 2 } else { i - pairs };
        let a = 1. / 256.;
        let b = 1. / 256.;
        let mixing = 1. / 256.;
        // The unrounded covariance duplicates 72 axes of a I + b 11^T.
        let mut data = vec![b; n * n];
        for i in 0..n {
            for j in 0..n {
                if group(i) == group(j) {
                    data[i * n + j] += a;
                }
            }
        }
        let rounding_defect = 6. / (1u64 << 60) as f64;
        data[1] += rounding_defect;
        data[n] += rounding_defect;
        // The basis mixes all of the group averages by I + mixing 11^T.
        let basis: Vec<Vec<f64>> = (0..m)
            .map(|r| {
                (0..n)
                    .map(|i| {
                        let g = group(i);
                        let copies = if g < pairs { 2. } else { 1. };
                        (if g == r { 1. + mixing } else { mixing }) / copies
                    })
                    .collect()
            })
            .collect();
        let c = DenseArtifact {
            exact: false,
            ..dense(n, data)
        };
        assert_eq!(
            q(c.data[0]).unwrap() - q(c.data[1]).unwrap(),
            q_int(-6) / q_int(1i128 << 60)
        );
        assert!(SpdCertificate::certify(&c).is_err());

        let cert = ProjectedSpdCertificate::certify(&c, &basis, 1e-17).unwrap();
        assert_eq!(cert.scales().len(), 183);
        let center = &cert.center.a;
        assert!(center.iter().all(|&v| v > 0.));
        assert!(center[0] < center[1..m].iter().sum::<f64>());
        assert!(cert.floor() > 0.1);
        let mut residual = vec![0.; m];
        residual[0] = cert.scales()[0];
        residual[1] = -cert.scales()[1];
        residual[m - 1] = cert.scales()[m - 1] / 2.;
        let gram = cert.gram_scaled(&[residual], &[vec![0.; m]]).unwrap();
        // P = a I + beta 11^T. The residual has squared norm 9/4 and sum 1/2.
        let (a, b, t, m) = (
            q(a).unwrap(),
            q(b).unwrap(),
            q(mixing).unwrap(),
            q_int(m as i128),
        );
        let beta = &b + (&a + &m * &b) * &t * (q_int(2) + &m * &t);
        let reference = (q_int(9) - &beta / (&a + m * &beta)) / (q_int(4) * a);
        enclose_tightly(&gram[0][0], &reference, 1e-8);
    }

    #[test]
    fn shifted_projection_encloses_correlated_gram_tightly() {
        let c = dense(3, vec![1., 0.6, 0.6, 0.6, 1., 0.6, 0.6, 0.6, 1.]);
        let basis = [vec![1., 0., 0.], vec![0., 1., 0.], vec![0., 0., 1.]];
        let cert = ProjectedSpdCertificate::certify(&c, &basis, 1e-6).unwrap();
        let center = &cert.center.a;
        assert!(center[0] < center[1] + center[2]);
        assert!(cert.floor() > 0.2);
        let gram = cert
            .gram_scaled(&[vec![1., 0., 0.]], &[vec![0.; 3]])
            .unwrap();
        let exact = q_int(20) / q_int(11);
        assert!(gram[0][0].lo < exact && exact < gram[0][0].hi);
        enclose_tightly(&gram[0][0], &exact, 1e-4);
    }

    #[test]
    fn folds_tiny_scaled_off_diagonals_into_radii() {
        let basis = [vec![0.25, 0.], vec![0., 0.25]];
        for tiny in [MIN_SCALED_ENTRY * 2., f64::MIN_POSITIVE] {
            let c = dense(2, vec![16., tiny, tiny, 64.]);
            let cert = ProjectedSpdCertificate::certify(&c, &basis, 0.).unwrap();
            assert_eq!(cert.center.a[1], 0.);
            assert_eq!(cert.center.a[2], 0.);
            assert!(cert.entry_radii[1] >= tiny / 32.);
            assert_eq!(cert.entry_radii[1], cert.entry_radii[2]);
            let gram = cert.gram_scaled(&[vec![1., 0.]], &[vec![0.; 2]]).unwrap();
            let off = q(tiny / 16.).unwrap();
            let reference = q_int(4) / (q_int(4) - &off * &off);
            enclose_tightly(&gram[0][0], &reference, 1e-10);
        }
    }

    #[test]
    fn rejects_exact_zero_projected_diagonal() {
        let c = dense(2, vec![0., 0., 0., 1.]);
        assert!(matches!(
            ProjectedSpdCertificate::certify(&c, &[vec![1., 0.]], 0.),
            Err(CertError::NonPositive(message)) if message == "nonpositive projected diagonal at 0"
        ));
    }

    #[test]
    fn detects_negative_projected_diagonal() {
        let c = dense(2, vec![1., 2., 2., 1.]);
        assert!(matches!(
            ProjectedSpdCertificate::certify(&c, &[vec![1., -1.]], 0.1),
            Err(CertError::Indefinite(message)) if message == "negative projected diagonal at 0"
        ));
    }

    #[test]
    fn refuses_positive_projected_diagonal_whose_radius_overlaps_zero() {
        let c = dense(2, vec![1., 0.5, 0.5, 1.]);
        assert!(matches!(
            ProjectedSpdCertificate::certify(&c, &[vec![1., -1.]], 0.3),
            Err(CertError::Loose(message)) if message == "projected diagonal overlaps zero"
        ));
    }

    #[test]
    fn encloses_exact_projected_gram() {
        let c = dense(3, vec![4., 0., 0., 0., 9., 0., 0., 0., 1.]);
        let basis = [vec![1., 1., 0.], vec![0., 0.75, -1.]];
        let cert = ProjectedSpdCertificate::certify(&c, &basis, 0.).unwrap();
        let [s, t] = *cert.scales() else {
            panic!("expected two projected axes")
        };
        let gram = cert
            .gram_scaled(
                &[vec![2. * s, 3. * t], vec![-s, 4. * t]],
                &[vec![0.; 2], vec![0.; 2]],
            )
            .unwrap();
        enclose_tightly(&gram[0][0], &(q_int(241) / q_int(133)), 1e-10);
        enclose_tightly(&gram[1][0], &(q_int(881) / q_int(266)), 1e-10);
        enclose_tightly(&gram[1][1], &(q_int(4289) / q_int(532)), 1e-10);
        assert_eq!(gram[0][1].lo, gram[1][0].lo);
        assert_eq!(gram[0][1].hi, gram[1][0].hi);
    }

    #[test]
    fn gram_encloses_both_rounding_extremes() {
        let c = dense(2, vec![1., 0., 0., 1.]);
        let cert = ProjectedSpdCertificate::certify(&c, &[vec![1., -1.]], 1. / 32.).unwrap();
        let s = cert.scales()[0];
        let gram = cert
            .gram_scaled(&[vec![s], vec![-2. * s]], &[vec![s / 16.], vec![0.]])
            .unwrap();
        // The true variance can range from 15/8 to 17/8, and the first residual from 15/16 to 17/16.
        assert!(gram[0][0].lo <= q_int(225) / q_int(544));
        assert!(gram[0][0].hi >= q_int(289) / q_int(480));
        assert!(gram[1][0].lo <= q_int(-17) / q_int(15));
        assert!(gram[1][0].hi >= q_int(-15) / q_int(17));
        assert!(&gram[0][0].hi - &gram[0][0].lo < q_int(1) / q_int(4));
        assert!(&gram[1][0].hi - &gram[1][0].lo < q_int(1) / q_int(3));
    }

    #[test]
    fn refuses_indefiniteness_asymmetry_and_ambiguous_rounding() {
        let basis = [vec![1., 0., 1.], vec![0., 1., 0.]];
        let indefinite = dense(3, vec![1., 3., 0., 3., 1., 0., 0., 0., 1.]);
        assert!(matches!(
            ProjectedSpdCertificate::certify(&indefinite, &basis, 1e-10),
            Err(CertError::Indefinite(message)) if message.starts_with("negative quadratic witness")
        ));
        let asymmetric = dense(3, vec![1., 0.25, 0., 0.5, 1., 0., 0., 0., 1.]);
        assert!(matches!(
            ProjectedSpdCertificate::certify(&asymmetric, &basis, 0.),
            Err(CertError::Asymmetric(_))
        ));

        let c = dense(2, vec![1., 1.001, 1.001, 1.]);
        assert!(matches!(
            ProjectedSpdCertificate::certify(&c, &[vec![1., 0.], vec![0., 1.]], 0.01),
            Err(CertError::Loose(_))
        ));
    }

    #[test]
    fn null_contrast_distinguishes_rounding_from_nonzero_data() {
        let v = [1., -1., 1.];
        let y = [1., 1., 5e-18];
        let compatible = ProjectedSpdCertificate::null_contrast(&v, &y, &[0., 0., 6e-18]).unwrap();
        assert!(compatible.contains_zero());
        let nonzero = ProjectedSpdCertificate::null_contrast(&v, &y, &[0., 0., 1e-18]).unwrap();
        assert!(nonzero.lo.is_positive());
    }
}
