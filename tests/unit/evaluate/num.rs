mod tests {
    use num_traits::{Signed, Zero};
    use plumb::evaluate::num::*;

    fn std_units() -> Units {
        plumb::syntax::resolve::resolve_modules(&[]).0.units
    }

    #[test]
    fn interval_products_match_four_corner_rounding() {
        for a in -3..=3 {
            for b in a..=3 {
                for c in -3..=3 {
                    for d in c..=3 {
                        let left = Interval::new(q_rat(a, 3), q_rat(b, 3));
                        let right = Interval::new(q_rat(c, 5), q_rat(d, 5));
                        let corners = [a * c, a * d, b * c, b * d];
                        let lo = q_rat(*corners.iter().min().unwrap(), 15);
                        let hi = q_rat(*corners.iter().max().unwrap(), 15);
                        assert_eq!(left.mul(&right), Interval::new(lo, hi));
                    }
                }
            }
        }
        let iv = Interval::new(q_rat(-3, 7), q_rat(10, 13));
        assert_eq!(
            iv.round_outward(3),
            Interval::new(q_rat(-1, 2), q_rat(7, 8))
        );
    }

    #[test]
    fn disjoint_enclosures_intersect_to_nothing() {
        let iv = |lo, hi| Interval::new(q_rat(lo, 4), q_rat(hi, 4));
        assert_eq!(iv(-2, 3).intersection(&iv(1, 6)), Some(iv(1, 3)));
        assert_eq!(iv(1, 6).intersection(&iv(-2, 3)), Some(iv(1, 3)));
        assert_eq!(iv(-2, 1).intersection(&iv(1, 6)), Some(iv(1, 1)));
        assert_eq!(iv(0, 1).intersection(&iv(2, 3)), None);
        assert_eq!(iv(2, 3).intersection(&iv(0, 1)), None);
    }

    #[test]
    fn fraction_free_ldlt_matches_exact_factors_and_refuses_invalid_covariances() {
        let mut covariance: Vec<Vec<Q>> = (0..8)
            .map(|i| {
                (0..8)
                    .map(|j| {
                        let rank_one = q_rat((i + 1) * (j + 1), 13);
                        if i == j {
                            rank_one + q_rat(3, 14)
                        } else {
                            rank_one
                        }
                    })
                    .collect()
            })
            .collect();
        let (l, d) = ldlt_factor(&covariance).unwrap();
        for (i, row) in covariance.iter().enumerate() {
            assert_eq!(l[i][i], q_one());
            assert!(d[i].is_positive());
            assert!(l[i][i + 1..].iter().all(Zero::is_zero));
            for (j, value) in row.iter().enumerate() {
                let reconstructed = d
                    .iter()
                    .enumerate()
                    .map(|(k, pivot)| &l[i][k] * pivot * &l[j][k])
                    .sum::<Q>();
                assert_eq!(&reconstructed, value);
            }
        }
        let residual = vec![q_one(); 8];
        let score = ldlt_chi2(&covariance, &residual).unwrap();
        assert!(score > q_int(8) && score < q_int(9));

        covariance[7] = covariance[6].clone();
        for row in &mut covariance {
            row[7] = row[6].clone();
        }
        assert!(ldlt_factor(&covariance).is_none());
        covariance[7][7] -= q_one();
        assert!(ldlt_factor(&covariance).is_none());
        covariance[0][7] += q_one();
        assert!(ldlt_factor(&covariance).is_none());
    }

    #[test]
    fn interval_exponents_use_the_correct_upper_corner_at_zero() {
        let base = |hi| Interval::new(q_zero(), hi);
        let below_one = base(q_rat(1, 2))
            .pow_interval(&Interval::new(q_one(), q_int(10_000)))
            .unwrap();
        assert_eq!(below_one.lo, q_zero());
        assert!(q_rat(1, 2) <= below_one.hi && below_one.hi < q_rat(5001, 10_000));
        let above_one = base(q_int(2))
            .pow_interval(&Interval::new(q_one(), q_int(3)))
            .unwrap();
        assert_eq!(above_one.lo, q_zero());
        assert!(q_int(8) <= above_one.hi && above_one.hi < q_rat(80_001, 10_000));
        assert_eq!(
            base(q_one()).pow_interval(&Interval::point(q_rat(8193, 2))),
            Some(base(q_one()))
        );
        assert!(base(q_one()).pow_interval(&Interval::from_int(0)).is_none());
        assert!(
            base(q_one())
                .pow_interval(&Interval::new(q_int(-1), q_one()))
                .is_none()
        );
    }

    #[test]
    fn certified_quadrature_encloses_flrw_benchmarks() {
        let integrate_flrw = |z_s: &Q, omega_m: &Q| {
            let om_j = Jet6::constant(Interval::point(omega_m.clone()));
            let one = Jet6::constant(Interval::point(q_one()));
            gauss_legendre_3_integrate(&q_zero(), z_s, 8, move |z| {
                let zp1_3 = one.add(&z).pow_int(3)?;
                let e2 = one.add(&om_j.mul(&zp1_3.sub(&one)));
                one.div(&e2.sqrt()?)
            })
        };
        // Einstein-de Sitter: integral_0^3 (1+z)^(-3/2) dz = 1 exactly.
        let eds = integrate_flrw(&q_int(3), &q_one()).unwrap();
        assert!(eds.lo <= q_one() && q_one() <= eds.hi);
        assert!(eds.width() < q_from_str("1e-10").unwrap());

        // LCDM Omega_m = 0.3, z = 1: reference 0.77142706642781...
        let lcdm = integrate_flrw(&q_one(), &q_rat(3, 10)).unwrap();
        let ref_lo = q_from_str("0.7714270664").unwrap();
        let ref_hi = q_from_str("0.7714270665").unwrap();
        assert!(lcdm.lo <= ref_hi && ref_lo <= lcdm.hi);
        assert!(lcdm.width() < q_from_str("1e-11").unwrap());
    }

    fn flrw_distance(scale: &Q, tolerance: &QuadTolerance) -> (Interval, usize) {
        let evaluations = std::cell::Cell::new(0usize);
        let scale_j = Jet6::constant(Interval::point(scale.clone()));
        let om_j = Jet6::constant(Interval::point(q_rat(3, 10)));
        let one = Jet6::constant(Interval::point(q_one()));
        let value = gauss_legendre_3_adaptive(&q_zero(), &q_one(), 8, tolerance, &|z| {
            evaluations.set(evaluations.get() + 1);
            let zp1_3 = one.add(&z).pow_int(3)?;
            let e2 = one.add(&om_j.mul(&zp1_3.sub(&one)));
            scale_j.div(&e2.sqrt()?)
        })
        .unwrap();
        (value, evaluations.get())
    }

    #[test]
    fn quadrature_refinement_is_relative_to_the_size_of_the_integral() {
        let standard = QuadTolerance::standard();
        let ref_lo = q_from_str("0.7714270664").unwrap();
        let ref_hi = q_from_str("0.7714270665").unwrap();
        let (unit, unit_evaluations) = flrw_distance(&q_one(), &standard);
        // 8 panels bisected to the depth cap, as an absolute width forces at 1e26, cost 4 * 8 * 4096.
        assert!(unit_evaluations < 1_000);
        // A Hubble distance in metres, and the same integral in a unit 1e56 times larger.
        for scale in ["1.3e26", "1.3e-30"] {
            let scale = q_from_str(scale).unwrap();
            let (value, evaluations) = flrw_distance(&scale, &standard);
            assert!(value.lo <= &ref_hi * &scale && &ref_lo * &scale <= value.hi);
            assert!(value.width() <= standard.width_for(&value) * q_int(2));
            assert!(
                evaluations <= unit_evaluations,
                "{evaluations} integrand evaluations against {unit_evaluations} at unit scale"
            );
        }
        assert!(unit.width() <= standard.width_for(&unit) * q_int(2));

        // A looser relative tolerance does less work and still encloses.
        let loose = QuadTolerance {
            abs: q_zero(),
            rel: q_rat(1, 1_000),
        };
        let metres = q_from_str("1.3e26").unwrap();
        let (value, evaluations) = flrw_distance(&metres, &loose);
        assert!(evaluations < unit_evaluations);
        assert!(value.lo <= &ref_hi * &metres && &ref_lo * &metres <= value.hi);
    }

    #[test]
    fn quadrature_tolerance_never_admits_a_wide_enclosure() {
        // 1 / x on [1/8, 1] from one panel: the first rounds are far too wide and must keep refining.
        let standard = QuadTolerance::standard();
        let one = Jet6::constant(Interval::point(q_one()));
        let value =
            gauss_legendre_3_adaptive(&q_rat(1, 8), &q_one(), 1, &standard, &|x| one.div(&x))
                .unwrap();
        let ln_8 = Interval::from_int(8).ln().unwrap();
        assert!(value.lo <= ln_8.lo && ln_8.hi <= value.hi);
        assert!(value.width() <= standard.width_for(&value) * q_int(2));

        // An integrand undefined on the range is declined, not enclosed.
        let singular =
            gauss_legendre_3_adaptive(&q_int(-1), &q_one(), 8, &standard, &|x| one.div(&x));
        assert_eq!(singular, None);
    }

    #[test]
    fn every_known_unit_has_a_dimension_and_an_exact_scale() {
        use plumb::syntax::ir::DimRatVec;
        use plumb::syntax::parser::UnitSymbols;

        let units = std_units();
        let symbols = UnitSymbols::default();
        for symbol in units.keys().map(String::as_str).chain(["1"]) {
            assert!(symbols.contains(symbol));
            assert!(DimRatVec::from_unit_symbol(&units, symbol).is_some());
            let scale = unit_symbol_scale(&units, symbol).unwrap_or_else(|| panic!("{symbol}"));
            assert!(scale.exact.is_positive(), "{symbol}");
        }
        assert_eq!(unit_symbol_scale(&units, "furlong"), None);
        // The radian and the parsec share the factor 1/pi: 1 rad = (pc / AU) arcsec.
        let radian = unit_symbol_scale(&units, "rad").unwrap();
        let parsec_per_au = unit_symbol_scale(&units, "pc")
            .unwrap()
            .mul(&unit_symbol_scale(&units, "AU").unwrap().pow(-1).unwrap())
            .unwrap();
        assert_eq!(radian, parsec_per_au);
        let arcsec = radian.interval().unwrap();
        assert!(arcsec.lo < q_from_str("206264.806247097").unwrap());
        assert!(arcsec.hi > q_from_str("206264.806247096").unwrap());
        assert!(arcsec.width() < q_from_str("1e-15").unwrap());
    }

    #[test]
    fn principal_values_extrema_poles_and_jets() {
        let turn = Interval::pi().mul(&Interval::point(q_rat(1, 2)));
        assert_eq!(turn.sin().hi, q_one());
        assert!(turn.tan().is_none());
        assert!(Interval::new(q_zero(), q_int(2)).tan().is_none());
        assert_eq!(
            Interval::point(q_int(10).pow(100)).sin(),
            Interval::new(-q_one(), q_one())
        );
        let x = Jet6::var(Interval::from_int(0));
        for (op, coefficient) in [
            (Elementary::Sin, q_rat(-1, 6)),
            (Elementary::Tan, q_rat(1, 3)),
            (Elementary::Atan, q_rat(-1, 3)),
            (Elementary::Asin, q_rat(1, 6)),
            (Elementary::Sinh, q_rat(1, 6)),
            (Elementary::Tanh, q_rat(-1, 3)),
        ] {
            let a = op.jet(&x).unwrap();
            assert!(
                a.c[3].lo <= coefficient && coefficient <= a.c[3].hi,
                "{op:?}"
            );
        }
        assert!(
            Elementary::Acos
                .jet(&Jet6::var(Interval::from_int(-1)))
                .is_none()
        );
    }

    #[test]
    fn interval_elementary_functions_enclose_known_values() {
        let s2 = Interval::from_int(2).sqrt().unwrap();
        assert!(&s2.lo * &s2.lo <= q_int(2) && &s2.hi * &s2.hi >= q_int(2));
        let e1 = Interval::from_int(1).exp();
        assert!(e1.lo > q_from_str("2.7182818284").unwrap());
        assert!(e1.hi < q_from_str("2.7182818285").unwrap());
        let l1 = e1.ln().unwrap();
        assert!(l1.lo <= q_one() && q_one() <= l1.hi);
    }

    #[test]
    fn high_precision_refines_transcendental_enclosures() {
        let baseline_pi = Interval::pi();
        let pc = unit_symbol_scale(&std_units(), "pc").unwrap();
        let parsec = || pc.interval().unwrap();
        let baseline_pc = parsec();
        let check = |enclosure: Interval, expected: &Q| {
            assert!(enclosure.lo <= *expected && *expected <= enclosure.hi);
            assert!(enclosure.width() < q_from_str("1e-108").unwrap());
        };
        with_interval_bits(384, || {
            let one = Interval::from_int(1);
            let two = Interval::from_int(2);
            let ten = Interval::from_int(10);
            check(two.sqrt().unwrap().sq(), &q_int(2));
            check(one.exp().ln().unwrap(), &q_one());
            check(ten.log10().unwrap(), &q_one());
            check(two.pow_rat(1, 3).unwrap().pow_int(3).unwrap(), &q_int(2));
            check(one.sin().sq().add(&one.cos().sq()), &q_one());
            check(two.atan().unwrap().tan().unwrap(), &q_int(2));
            let pi = Interval::pi();
            assert!(baseline_pi.lo < pi.lo && pi.hi < baseline_pi.hi);
            check(
                parsec()
                    .mul(&pi)
                    .div(&Interval::point(pc.exact.clone()))
                    .unwrap(),
                &q_one(),
            );
            check(
                GaussLegendre3::new().unwrap().node_offset.sq(),
                &q_rat(3, 5),
            );
        });
        assert_eq!(Interval::pi(), baseline_pi);
        assert_eq!(parsec(), baseline_pc);
    }

    #[test]
    fn precision_scope_restores_after_nested_panic() {
        assert_eq!(interval_bits(), INTERVAL_BITS);
        let (_, capped) = with_interval_attempt(160, || {
            QUADRATURE_CAPPED.set(true);
            let result = std::panic::catch_unwind(|| {
                with_interval_attempt(256, || {
                    assert_eq!(interval_bits(), 256);
                    assert!(!QUADRATURE_CAPPED.get());
                    panic!("exercise precision scope unwinding");
                });
            });
            assert!(result.is_err());
            assert_eq!(interval_bits(), 160);
        });
        assert!(capped);
        assert_eq!(interval_bits(), INTERVAL_BITS);
        assert!(!QUADRATURE_CAPPED.get());
    }
}

mod adaptive_tests {
    use num_bigint::BigInt;
    use num_traits::{Signed, Zero};
    use plumb::evaluate::num::*;
    use std::cell::Cell;

    #[test]
    fn quadrature_can_stop_when_the_signed_enclosure_decides_the_comparison() {
        let evaluations = Cell::new(0);
        let (value, capped) = with_interval_attempt(INTERVAL_BITS, || {
            with_quadrature_stop(
                |total| total.hi < q_zero(),
                || {
                    quadrature(
                        &q_one(),
                        &q_zero(),
                        8,
                        &QuadTolerance::standard(),
                        &|_| {
                            evaluations.set(evaluations.get() + 1);
                            Some(Interval::new(q_one(), q_int(2)))
                        },
                        &|_| None,
                    )
                    .unwrap()
                },
            )
        });
        assert_eq!(value, Interval::new(q_int(-2), q_int(-1)));
        assert_eq!(evaluations.get(), 8);
        assert!(!capped);
    }

    #[test]
    fn a_refinement_disjoint_from_its_parent_refuses_instead_of_meeting() {
        let refine = |children: Interval, retain_on_failure| {
            adaptive_enclosure(
                vec![(q_zero(), q_one())],
                &QuadTolerance {
                    abs: q_zero(),
                    rel: q_zero(),
                },
                &QuadLimits {
                    max_evals: 3,
                    stall_after: 12,
                    retain_on_failure,
                },
                |a, b| {
                    Some(if (b - a) == q_one() {
                        Interval::new(q_zero(), q_int(2)).into()
                    } else {
                        children.clone().into()
                    })
                },
                |_| false,
                |_| true,
                Interval::add,
            )
        };
        for retain in [false, true] {
            assert_eq!(
                refine(Interval::point(q_int(3)), retain),
                Err(QuadratureFailure::InconsistentEnclosure)
            );
            assert_eq!(
                refine(Interval::new(q_int(1), q_int(2)), retain),
                Ok((Interval::point(q_int(2)), false))
            );
        }
        assert_eq!(
            adaptive_enclosure(
                vec![(q_zero(), q_one())],
                &QuadTolerance {
                    abs: q_zero(),
                    rel: q_zero(),
                },
                &QuadLimits {
                    max_evals: 3,
                    stall_after: 12,
                    retain_on_failure: false,
                },
                |_, _| None,
                |_| false,
                |_| true,
                Interval::add,
            ),
            Err(QuadratureFailure::Undefined)
        );
        // Through quadrature_unit and quadrature, disjoint refinements surface InconsistentEnclosure
        // rather than masquerading as an undefined integrand.
        let disjoint_unit = quadrature_unit(
            &QuadTolerance {
                abs: q_zero(),
                rel: q_zero(),
            },
            |t| {
                Some(if t.width() == q_rat(1, 8) {
                    Interval::new(q_zero(), q_int(2))
                } else {
                    Interval::point(q_int(3))
                })
            },
            |_| None,
            |_| true,
            Interval::add,
        );
        assert_eq!(disjoint_unit, Err(QuadratureFailure::InconsistentEnclosure));
        let undefined_unit = quadrature_unit(
            &QuadTolerance::standard(),
            |_| None,
            |_| None,
            |_| true,
            Interval::add,
        );
        assert_eq!(undefined_unit, Err(QuadratureFailure::Undefined));
        assert!(QuadratureFailure::INCONSISTENT_DETAIL.contains("disjoint"));
        assert!(!QuadratureFailure::INCONSISTENT_DETAIL.contains("not defined"));
    }

    #[test]
    fn quadrature_uses_remaining_evaluations_on_widest_offending_panel() {
        let mut evaluated = Vec::new();
        let tolerance = QuadTolerance {
            abs: q_zero(),
            rel: q_zero(),
        };
        let (_, capped) = adaptive_enclosure(
            (0..3).map(|i| (q_int(i), q_int(i + 1))).collect(),
            &tolerance,
            &QuadLimits {
                max_evals: 5,
                stall_after: 12,
                retain_on_failure: false,
            },
            |a, b| {
                evaluated.push((a.clone(), b.clone()));
                let scale = if a < &q_one() { q_one() } else { q_int(2) };
                Some(Interval::new(q_zero(), scale * (b - a)).into())
            },
            |_| false,
            |_| true,
            Interval::add,
        )
        .unwrap();
        assert!(capped);
        assert_eq!(evaluated.len(), 5);
        assert_eq!(
            evaluated[3..],
            [(q_one(), q_rat(3, 2)), (q_rat(3, 2), q_int(2))]
        );
    }

    #[test]
    fn higher_precision_never_relaxes_a_tighter_tolerance() {
        let standard = QuadTolerance::standard();
        let tighter = QuadTolerance {
            abs: q_from_str("1e-50").unwrap(),
            rel: q_from_str("1e-14").unwrap(),
        };
        assert_eq!(standard.at_working_precision(), standard);
        with_interval_bits(160, || {
            let effective = standard.at_working_precision();
            assert!(effective.abs < standard.abs && effective.rel < standard.rel);
            assert_eq!(tighter.at_working_precision(), tighter);
        });
    }

    #[test]
    fn quadrature_resolves_steep_endpoint_past_twelve_bisections() {
        let constant = |n| Jet6::constant(Interval::point(n));
        let scale = q_rat(1, 100_000);
        let deepest = Cell::new(0);
        let tolerance = QuadTolerance::standard();
        let integral = gauss_legendre_3_adaptive(&q_zero(), &q_one(), 1, &tolerance, &|x| {
            let width = x.c[0].width();
            if !width.is_zero() {
                deepest.set(deepest.get().max(width.denom().bits()));
            }
            constant(q_one()).div(&x.add(&constant(scale.clone())))
        })
        .unwrap();
        let reference = Interval::from_int(100_001).ln().unwrap();
        assert!(integral.lo <= reference.lo && reference.hi <= integral.hi);
        assert!(integral.width() <= tolerance.width_for(&integral));
        // A dyadic panel beyond depth twelve has denominator > 2^12.
        assert!(deepest.get() > 13);
    }

    #[test]
    fn parameter_width_dominated_quadrature_does_not_bisect() {
        let parameter = Interval::new(q_one(), q_int(2));
        let mut splits = 0;
        let result = quadrature_unit(
            &QuadTolerance {
                abs: q_zero(),
                rel: q_rat(1, 1 << 40),
            },
            |_| Some(parameter.clone()),
            |_| Some(Jet6::constant(parameter.clone())),
            |count| {
                splits += count;
                true
            },
            Interval::add,
        )
        .unwrap();
        assert_eq!(splits, 0);
        assert_eq!(result, parameter);
    }

    #[test]
    fn an_enclosure_as_wide_as_the_tolerance_stops_refinement() {
        // A nested integral's enclosure carries a relative width near the 1e-12 tolerance.
        let parameter = Interval::new(q_one(), q_one() + q_from_str("1e-12").unwrap());
        let evaluations = Cell::new(0);
        let integral =
            gauss_legendre_3_adaptive(&q_zero(), &q_one(), 8, &QuadTolerance::standard(), &|x| {
                evaluations.set(evaluations.get() + 1);
                Some(x.exp().mul(&Jet6::constant(parameter.clone())))
            })
            .unwrap();
        let e_minus_one = Interval::from_int(1).exp().sub(&Interval::from_int(1));
        let exact = e_minus_one.mul(&parameter);
        assert!(integral.lo <= exact.lo && exact.hi <= integral.hi);
        let floor = exact.width();
        assert!(integral.width() * q_int(8) <= floor * q_int(9));
        assert!(evaluations.get() < 200, "{}", evaluations.get());
    }

    #[test]
    fn fast_dyadic_and_q_cmp_match_exact_rational_order_and_enclosure() {
        let samples = [
            q_zero(),
            q_int(-12),
            q_int(12),
            q_rat(-12, 8),
            q_rat(-3, 4),
            q_rat(-1, 3),
            q_rat(-1, 1024),
            q_rat(1, 1024),
            q_rat(1, 3),
            q_rat(2, 3),
            q_rat(3, 4),
            q_rat(999_999, 1_000_000),
            q_rat(1_000_000, 999_999),
            q_dyadic(BigInt::from(-12), 2),
            q_dyadic(BigInt::from(-12), 1),
            q_dyadic(BigInt::from(-6), 3),
            q_dyadic(BigInt::from(0), 17),
        ];
        for a in &samples {
            assert!(a.denom().is_positive());
            for b in &samples {
                assert_eq!(q_cmp(a, b), a.cmp(b), "q_cmp({a}, {b})");
                assert_eq!(q_eq(a, b), a == b, "q_eq({a}, {b})");
            }
        }
        // Verify outward rounding encloses exact sums, differences, and products across sign quadrants.
        let intervals = [
            Interval::new(q_rat(-5, 3), q_rat(-1, 7)),
            Interval::new(q_rat(-2, 3), q_rat(3, 5)),
            Interval::new(q_rat(1, 11), q_rat(7, 3)),
        ];
        for a in &intervals {
            for b in &intervals {
                let prod = a.mul(b);
                for x in [&a.lo, &a.hi] {
                    for y in [&b.lo, &b.hi] {
                        let exact = x * y;
                        assert!(prod.lo <= exact && exact <= prod.hi, "{a:?} * {b:?}");
                    }
                }
                let sum = a.add(b);
                assert!(sum.lo <= &a.lo + &b.lo && &a.hi + &b.hi <= sum.hi);
                let diff = a.sub(b);
                assert!(diff.lo <= &a.lo - &b.hi && &a.hi - &b.lo <= diff.hi);
            }
        }
    }

    #[test]
    fn bareiss_and_component_ldlt_match_exact_rational_ldlt() {
        // Interleaved block-diagonal + coupled rational matrix (tests connected components & Bareiss).
        let n = 6;
        let mut cov = vec![vec![q_zero(); n]; n];
        // Component {0, 2, 5}
        let entries = [
            (0, 0, q_rat(7, 3)),
            (0, 2, q_rat(-2, 5)),
            (0, 5, q_rat(1, 7)),
            (2, 2, q_rat(9, 4)),
            (2, 5, q_rat(3, 11)),
            (5, 5, q_rat(5, 2)),
            // Component {1, 4}
            (1, 1, q_rat(4, 1)),
            (1, 4, q_rat(-3, 2)),
            (4, 4, q_rat(3, 1)),
            // Singleton component {3}
            (3, 3, q_rat(11, 13)),
        ];
        for (i, j, v) in entries {
            cov[i][j] = v.clone();
            cov[j][i] = v;
        }
        let (l, d) = ldlt_factor(&cov).expect("SPD matrix factors");
        // Verify exact reconstruction L D L^T == cov.
        for i in 0..n {
            for j in 0..n {
                let mut sum = q_zero();
                for k in 0..n {
                    sum += &l[i][k] * &d[k] * &l[j][k];
                }
                assert_eq!(sum, cov[i][j], "mismatch at ({i}, {j})");
            }
        }
        // Verify non-SPD and asymmetric matrices return None.
        let mut bad = cov.clone();
        bad[1][4] = q_rat(4, 1);
        bad[4][1] = q_rat(4, 1);
        assert!(ldlt_factor(&bad).is_none());
        let mut asym = cov;
        asym[0][2] = q_rat(1, 5);
        assert!(ldlt_factor(&asym).is_none());
    }
}
