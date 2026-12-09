use plumb::evaluate::num::*;

type Pair = (TaylorModel, TaylorModel);

fn boxes() -> Vec<[Interval; 2]> {
    vec![
        [
            Interval::new(q_rat(-1, 3), q_rat(1, 2)),
            Interval::new(q_rat(1, 5), q_rat(7, 5)),
        ],
        [
            Interval::new(q_rat(9, 10), q_rat(11, 10)),
            Interval::new(q_rat(-1, 100), q_rat(1, 100)),
        ],
        [
            Interval::new(q_int(-2), q_int(3)),
            Interval::new(q_int(-1), q_int(1)),
        ],
    ]
}

fn samples() -> Vec<Q> {
    [-8, -7, -3, 0, 1, 5, 8]
        .into_iter()
        .map(|k| q_rat(k, 8))
        .collect()
}

fn coordinate(domain: &Interval, u: &Q) -> Q {
    let mid = (&domain.lo + &domain.hi) / q_int(2);
    let radius = &domain.hi - &mid;
    mid + radius * u
}

/// A function given both as a Taylor-model program and as the same program on point intervals.
struct Case {
    name: &'static str,
    model: fn(&Pair) -> Option<TaylorModel>,
    point: fn(&Interval, &Interval) -> Option<Interval>,
}

fn third() -> Interval {
    Interval::point(q_rat(7, 10))
}

fn cases() -> Vec<Case> {
    vec![
        Case {
            name: "cancellation x*y - x*y + x",
            model: |(x, y)| Some(x.mul(y).sub(&x.mul(y)).add(x)),
            point: |x, y| Some(x.mul(y).sub(&x.mul(y)).add(x)),
        },
        Case {
            name: "exp(x) * exp(-x)",
            model: |(x, _)| Some(x.exp()?.mul(&x.neg().exp()?)),
            point: |x, _| Some(x.exp().mul(&x.neg().exp())),
        },
        Case {
            name: "sqrt(1 + x^2 + y^2)",
            model: |(x, y)| {
                TaylorModel::constant(&Interval::from_int(1))
                    .add(&x.mul(x))
                    .add(&y.mul(y))
                    .sqrt()
            },
            point: |x, y| Interval::from_int(1).add(&x.sq()).add(&y.sq()).sqrt(),
        },
        Case {
            name: "ln(4 + x * y) - x",
            model: |(x, y)| {
                Some(
                    TaylorModel::constant(&Interval::from_int(4))
                        .add(&x.mul(y))
                        .ln()?
                        .sub(x),
                )
            },
            point: |x, y| Some(Interval::from_int(4).add(&x.mul(y)).ln()?.sub(x)),
        },
        Case {
            name: "sin(x) * cos(y) + cos(x)",
            model: |(x, y)| Some(x.sin()?.mul(&y.cos()?).add(&x.cos()?)),
            point: |x, y| Some(x.sin().mul(&y.cos()).add(&x.cos())),
        },
        Case {
            name: "(x + y) / (5 + x)",
            model: |(x, y)| {
                x.add(y)
                    .div(&TaylorModel::constant(&Interval::from_int(5)).add(x))
            },
            point: |x, y| x.add(y).div(&Interval::from_int(5).add(x)),
        },
        Case {
            name: "(x - y)^3",
            model: |(x, y)| x.sub(y).pow_int(3),
            point: |x, y| x.sub(y).pow_int(3),
        },
        Case {
            name: "(6 + x)^(-2) * y",
            model: |(x, y)| {
                Some(
                    TaylorModel::constant(&Interval::from_int(6))
                        .add(x)
                        .pow_int(-2)?
                        .mul(y),
                )
            },
            point: |x, y| Some(Interval::from_int(6).add(x).pow_int(-2)?.mul(y)),
        },
        Case {
            name: "(3 + x)^(1/3)",
            model: |(x, _)| {
                TaylorModel::constant(&Interval::from_int(3))
                    .add(x)
                    .pow_rat(1, 3)
            },
            point: |x, _| Interval::from_int(3).add(x).pow_rat(1, 3),
        },
        Case {
            name: "(4 + y)^0.7 * x",
            model: |(x, y)| {
                Some(
                    TaylorModel::constant(&Interval::from_int(4))
                        .add(y)
                        .pow_constant(&third())?
                        .mul(x),
                )
            },
            point: |x, y| Some(Interval::from_int(4).add(y).pow_interval(&third())?.mul(x)),
        },
    ]
}

#[test]
fn taylor_models_enclose_sampled_true_values() {
    for order in [1u8, 2, 3, 5] {
        for (index, domain) in boxes().into_iter().enumerate() {
            let x = TaylorModel::variable(0, &domain[0], order);
            let y = TaylorModel::variable(1, &domain[1], order);
            for case in cases() {
                let Some(model) = (case.model)(&(x.clone(), y.clone())) else {
                    // A low order on the wide box may enclose a root argument across zero.
                    assert_eq!(index, 2, "{} has no model of order {order}", case.name);
                    continue;
                };
                let range = model.range();
                for u in samples() {
                    for v in samples() {
                        let truth = with_interval_bits(384, || {
                            (case.point)(
                                &Interval::point(coordinate(&domain[0], &u)),
                                &Interval::point(coordinate(&domain[1], &v)),
                            )
                        })
                        .expect("point value");
                        let enclosure = model.evaluate(&[u.clone(), v.clone()]);
                        for bound in [&enclosure, &range] {
                            assert!(
                                bound.lo <= truth.lo && truth.hi <= bound.hi,
                                "{} order {order} on {domain:?} at ({u}, {v}): {truth:?} outside {bound:?}",
                                case.name
                            );
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn taylor_models_shrink_dependency_bloat() {
    let domain = Interval::new(q_rat(9, 10), q_rat(11, 10));
    let x = TaylorModel::variable(0, &domain, 2);
    // x * x - x * x + x: plain intervals keep the full product width.
    let plain = domain.mul(&domain).sub(&domain.mul(&domain)).add(&domain);
    let model = x.mul(&x).sub(&x.mul(&x)).add(&x).range();
    assert_eq!(model, domain);
    assert!(plain.width() > q_int(3) * model.width());
    // exp(x) * exp(-x) is one; plain intervals see a width of about 0.4.
    let plain = domain.exp().mul(&domain.neg().exp());
    let model = x.exp().unwrap().mul(&x.neg().exp().unwrap()).range();
    assert!(model.lo <= q_one() && q_one() <= model.hi);
    assert!(plain.width() > q_int(10) * model.width(), "{model:?}");
    // A near-cancelling residual: 1/(1 + x) - (1 - x + x^2) is O(x^3) on a small box.
    let small = Interval::new(q_rat(-1, 50), q_rat(1, 50));
    let t = TaylorModel::variable(0, &small, 3);
    let one = TaylorModel::constant(&Interval::from_int(1));
    let model = one
        .add(&t)
        .recip()
        .unwrap()
        .sub(&one.sub(&t).add(&t.mul(&t)))
        .range();
    let plain = Interval::from_int(1)
        .add(&small)
        .recip()
        .unwrap()
        .sub(&Interval::from_int(1).sub(&small).add(&small.sq()));
    assert!(model.width() < q_rat(1, 50_000), "{model:?}");
    assert!(plain.width() > q_int(1000) * model.width());
}

#[test]
fn taylor_models_refuse_invalid_domains() {
    let across = Interval::new(q_rat(-1, 2), q_rat(1, 2));
    let x = TaylorModel::variable(0, &across, 2);
    assert!(x.ln().is_none());
    assert!(x.sqrt().is_none());
    assert!(x.recip().is_none());
    assert!(x.pow_rat(1, 2).is_none());
    assert!(
        TaylorModel::constant(&Interval::from_int(1))
            .div(&x)
            .is_none()
    );
    let huge = TaylorModel::variable(0, &Interval::new(q_int(0), q_int(5000)), 2);
    assert!(huge.exp().is_none());
    let positive = TaylorModel::variable(0, &Interval::new(q_rat(1, 2), q_int(2)), 2);
    assert!(positive.ln().is_some());
}

#[test]
fn long_taylor_model_chains_keep_dyadic_coefficients_and_enclosures() {
    let domain = Interval::new(q_rat(1, 3), q_rat(2, 3));
    let two = TaylorModel::constant(&Interval::from_int(2));
    let x = TaylorModel::variable(0, &domain, 4);
    let mut model = x.clone();
    for _ in 0..12 {
        model = model.mul(&x).add(&two).ln().unwrap().add(&x);
    }
    for (_, c) in model.terms() {
        assert!(c.denom().bits() <= u64::from(INTERVAL_BITS) + 64);
    }
    for u in samples() {
        let truth = with_interval_bits(384, || {
            let x = Interval::point(coordinate(&domain, &u));
            let mut value = x.clone();
            for _ in 0..12 {
                value = value
                    .mul(&x)
                    .add(&Interval::from_int(2))
                    .ln()
                    .unwrap()
                    .add(&x);
            }
            value
        });
        let enclosure = model.evaluate(&[u]);
        assert!(enclosure.lo <= truth.lo && truth.hi <= enclosure.hi);
    }
}

#[test]
fn taylor_compositions_match_the_full_jet_bit_for_bit() {
    use num_traits::Signed;
    let one = || Jet6::constant(Interval::from_int(1));
    // (lo, hi, every composition of x and x + bump defined)
    let bases = [
        (q_rat(1, 1_000_000), q_rat(3, 1_000_000), false),
        (q_rat(1, 1000), q_int(1), true),
        (q_rat(-3, 1_000_000), q_rat(-1, 1_000_000), false),
        (q_rat(9, 10), q_rat(11, 10), true),
        (q_rat(1, 3), q_int(7), true),
        (q_rat(2, 3), q_rat(2, 3), true),
    ];
    for bits in [INTERVAL_BITS, 160, 256] {
        with_interval_bits(bits, || {
            for order in 1..=MAX_TAYLOR_ORDER {
                for (lo, hi, defined) in &bases {
                    let x = TaylorModel::variable(0, &Interval::new(lo.clone(), hi.clone()), order);
                    let y =
                        TaylorModel::variable(1, &Interval::new(q_rat(-1, 9), q_rat(1, 7)), order);
                    let bump = y.mul(&y).scale(&q_rat(1, 4_000_000));
                    for (form, base) in [x.clone(), x.add(&bump), x.mul(&x).add(&bump)]
                        .into_iter()
                        .enumerate()
                    {
                        let range = base.range();
                        let positive = range.lo.is_positive();
                        let full = |ok: bool, f: &dyn Fn(&Jet6) -> Option<Jet6>| {
                            ok.then(|| base.compose(f)).flatten()
                        };
                        let pairs = [
                            (
                                base.sqrt(),
                                full(!range.lo.is_negative(), &|j: &Jet6| j.sqrt()),
                            ),
                            (
                                base.recip(),
                                full(!range.contains_zero(), &|j: &Jet6| one().div(j)),
                            ),
                            (
                                base.exp(),
                                full(range.try_exp().is_some(), &|j: &Jet6| Some(j.exp())),
                            ),
                            (base.ln(), full(positive, &|j: &Jet6| j.ln())),
                            (
                                base.pow_rat(1, 3),
                                full(positive, &|j: &Jet6| j.pow_rat(1, 3)),
                            ),
                            (
                                base.pow_rat(-7, 10),
                                full(positive, &|j: &Jet6| j.pow_rat(-7, 10)),
                            ),
                        ];
                        for (limited, full) in pairs {
                            assert_eq!(limited, full);
                            assert!(
                                !defined || form == 2 || limited.is_some(),
                                "{lo}..{hi} form {form}"
                            );
                        }
                    }
                }
            }
        });
    }
}
