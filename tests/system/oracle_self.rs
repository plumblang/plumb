//! The oracle is the ground truth for every pending spec, so it is itself tested live.
use crate::support::fixtures::{json, matrix, table_column};
use crate::support::generator::{Gen, seeds};
use crate::support::oracle::*;

#[test]
fn rationals_reduce_order_and_parse_exactly() {
    assert_eq!(rat(6, -8), rat(-3, 4));
    assert_eq!(rat(-3, 4).to_string(), "-3/4");
    assert_eq!(Rat::int(200).to_string(), "200");
    assert_eq!(Rat::dec("2.1e-5"), rat(21, 1_000_000));
    assert_eq!(Rat::dec("1.22e19"), Rat::int(12_200_000_000_000_000_000));
    assert_eq!(Rat::dec("-0.012"), rat(-3, 250));
    assert_eq!(Rat::parse("-3/4"), Some(rat(-3, 4)));
    assert_eq!(Rat::parse("1.2.3"), None);
    assert_eq!(Rat::parse("x"), None);
    assert!(rat(1, 3) < rat(34, 100) && rat(-1, 2) < Rat::ZERO);
    assert_eq!(rat(2, 3).pow(-2), rat(9, 4));
    assert_eq!(rat(-7, 2).floor(), -4);
}

#[test]
fn canonical_parse_accepts_only_the_display_spelling() {
    for v in [
        Rat::ZERO,
        Rat::int(-7),
        Rat::int(200),
        rat(-3, 4),
        rat(1090, 401),
    ] {
        assert_eq!(Rat::parse_canonical(&v.to_string()), Some(v));
    }
    for bad in [
        "0.5", "1e3", "+1", "-0", "007", "2/4", "3/1", "1/-2", "-1/-2", "1/0", " 1", "1 ", "1/2/3",
        "", "-", "/2", "abc", "0x10",
    ] {
        assert_eq!(Rat::parse_canonical(bad), None, "`{bad}` is not canonical");
    }
}

#[test]
fn rational_field_laws_hold_on_a_seeded_family() {
    for seed in seeds() {
        let mut g = Gen::new(seed);
        let (a, b, c) = (g.rat(50, 40), g.rat(50, 40), g.nonzero_rat(50, 40));
        assert_eq!((a + b) * c, a * c + b * c);
        assert_eq!(a - a, Rat::ZERO);
        assert_eq!(c / c, Rat::ONE);
        assert_eq!((a / c) * c, a);
    }
}

#[test]
fn ldlt_chi2_matches_hand_computation_and_refuses_non_spd() {
    let cov = vec![vec![rat(4, 1), rat(2, 1)], vec![rat(2, 1), rat(3, 1)]];
    // C^{-1} = [[3, -2], [-2, 4]] / 8, so r = (1, 1) gives (3 - 4 + 4) / 8.
    assert_eq!(ldlt_chi2(&cov, &[Rat::ONE, Rat::ONE]), Some(rat(3, 8)));
    let singular = vec![vec![rat(1, 1), rat(1, 1)], vec![rat(1, 1), rat(1, 1)]];
    assert_eq!(ldlt_chi2(&singular, &[Rat::ONE, Rat::ZERO]), None);
    let asymmetric = vec![vec![rat(2, 1), rat(1, 1)], vec![rat(0, 1), rat(2, 1)]];
    assert!(!is_spd(&asymmetric));
}

#[test]
fn joint_mean_oracle_gives_200() {
    let ys = [Rat::ZERO, Rat::int(2)];
    let sigma = rat(1, 10);
    assert_eq!(shared_mean_chi2(&ys[..1], sigma, Rat::ZERO), Rat::ZERO);
    assert_eq!(shared_mean_chi2(&ys[1..], sigma, Rat::int(2)), Rat::ZERO);
    assert_eq!(shared_mean_chi2(&ys, sigma, Rat::ONE), Rat::int(200));
}

#[test]
fn desi_template_chi2_is_exact_and_permutation_invariant() {
    let cov = matrix(&json("desi_bao.cov.json"));
    let data = table_column(&json("desi_bao.table.json"), "value");
    let pred = table_column(&json("desi_bao.template.json"), "value");
    let r: Vec<Rat> = data.iter().zip(&pred).map(|(d, p)| *d - *p).collect();
    let base = ldlt_chi2(&cov, &r).expect("synthetic covariance is SPD");
    assert_eq!(base, rat(3229, 2100));

    let mut perm: Vec<usize> = (0..r.len()).collect();
    perm.swap(11, 12);
    let cov_p: Vec<Vec<Rat>> = perm
        .iter()
        .map(|&i| perm.iter().map(|&j| cov[i][j]).collect())
        .collect();
    let r_p: Vec<Rat> = perm.iter().map(|&i| r[i]).collect();
    assert_eq!(ldlt_chi2(&cov_p, &r_p), Some(base));
}

#[test]
fn standard_model_generation_is_anomaly_free_and_witten_even() {
    let a = anomalies(&sm_generation());
    for (_, v) in a.by_claim() {
        assert_eq!(v, Rat::ZERO);
    }
    assert_eq!(a.su2_witten_index, 4);
    assert_eq!(a.witten_residual(), 0);
    assert!(a.witten_ok());
    assert_eq!(
        [2, 3, 4, 6].map(su2_dynkin_index),
        [rat(1, 2), Rat::int(2), Rat::int(5), rat(35, 2)]
    );
    let multiplet = |d2| Weyl {
        label: "R",
        d3: 1,
        d2,
        t3: Rat::ZERO,
        t2: su2_dynkin_index(d2),
        a3: 0,
        y: Rat::ZERO,
    };
    let mut quartet = sm_generation();
    quartet.push(multiplet(4));
    let q = anomalies(&quartet);
    assert_eq!((q.su2_witten_index, q.witten_residual()), (14, 0));
    assert!(q.by_claim().iter().all(|(_, v)| v.is_zero()));
    let mut sextet = sm_generation();
    sextet.push(multiplet(6));
    let s6 = anomalies(&sextet);
    assert_eq!((s6.su2_witten_index, s6.witten_residual()), (39, 1));
    assert!(s6.by_claim().iter().all(|(_, v)| v.is_zero()));

    let mut flipped = sm_generation();
    flipped[4].y = Rat::int(-1);
    let f = anomalies(&flipped);
    assert_eq!(
        (f.grav_u1, f.u1_cubed, f.su2_su2_u1, f.su3_su3_u1),
        (Rat::int(-2), Rat::int(-2), Rat::ZERO, Rat::ZERO)
    );

    let mut extra = sm_generation();
    extra.push(Weyl {
        label: "H",
        d3: 1,
        d2: 2,
        t3: Rat::ZERO,
        t2: rat(1, 2),
        a3: 0,
        y: Rat::ZERO,
    });
    let e = anomalies(&extra);
    assert!(e.by_claim().iter().all(|(_, v)| v.is_zero()));
    assert!(!e.witten_ok());

    let mut singlet = sm_generation();
    singlet.push(Weyl {
        label: "S",
        d3: 1,
        d2: 1,
        t3: Rat::ZERO,
        t2: Rat::ZERO,
        a3: 0,
        y: Rat::ONE,
    });
    let s = anomalies(&singlet);
    assert_eq!(
        (s.grav_u1, s.u1_cubed, s.su2_su2_u1, s.su3_su3_u1),
        (Rat::ONE, Rat::ONE, Rat::ZERO, Rat::ZERO)
    );
}

#[test]
fn two_higgs_doublet_witness_and_control() {
    let k = thdm_path(Rat::int(6), 1);
    assert_eq!(k[1] * k[1] + k[2] * k[2] + k[3] * k[3], k[0] * k[0]);
    assert_eq!(thdm_v(k), Rat::int(-11));
    assert_eq!(thdm_v(thdm_path(Rat::int(5), 1)), Rat::int(-9));
    assert_eq!(thdm_v(thdm_path(Rat::int(6), -1)), Rat::int(13));
    assert_eq!(thdm_control_minimum(Rat::ZERO), rat(-1, 4));
    assert_eq!(thdm_control_v(rat(1, 2), Rat::ZERO), rat(-1, 4));
    for seed in seeds() {
        let mut g = Gen::new(seed);
        let k1 = rat(g.int(-100, 99), 100);
        let k0 = rat(g.int(0, 1000), 37);
        assert!(thdm_control_v(k0, k1) >= rat(-1, 4));
        assert_eq!(thdm_control_minimum(k1), rat(-1, 4));
    }
}

#[test]
fn chsh_local_vertices_and_larsson_threshold() {
    assert_eq!(chsh_vertex_max([1, 1, 1, -1]), Rat::int(2));
    assert_eq!(chsh_vertex_max([1, 1, 1, 1]), Rat::int(4));
    let s = Rat::dec("2.73");
    assert_eq!(larsson_threshold(s), rat(400, 473));
    assert_eq!(larsson_bound(rat(400, 473)), s);
    assert!(larsson_bound(rat(401, 473)) < s);
    assert_eq!(larsson_bound(rat(401, 473)), rat(1090, 401));
    assert_eq!(larsson_bound(rat(1, 20)), Rat::int(4));
    let (sigma, five) = (rat(1, 50), Rat::int(5));
    assert_eq!(larsson_excess(s, sigma, rat(1, 20)), rat(-127, 2));
    assert_eq!(larsson_excess(s, sigma, rat(400, 473)), Rat::ZERO);
    assert_eq!(larsson_excess(s, sigma, rat(401, 473)), rat(473, 802));
    assert!(larsson_excess(s, sigma, rat(401, 473)) <= five);
    assert_eq!(larsson_excess(s, sigma, rat(400, 463)), five);
    assert_eq!(larsson_bound(rat(401, 463)), rat(1050, 401));
    assert_eq!(larsson_excess(s, sigma, rat(401, 463)), rat(4473, 802));
    assert!(larsson_excess(s, sigma, rat(401, 463)) > five);
}

#[test]
fn gravity_brackets_enclose_known_values() {
    let e = exp_bracket(-Rat::ONE, 20);
    // exp(-1) = 0.367879441171442321...
    assert!(e.lo > Rat::dec("0.367879441171442") && e.hi < Rat::dec("0.367879441171443"));
    assert!(e.width() < rat(1, 1_000_000_000_000_000));
    let excess = yukawa_excess(rat(1, 10), Rat::ONE, 20);
    assert!(excess.lo > rat(1, 100) && excess.hi < rat(1, 13));
    // A repulsive coupling flips the bracket: -1/(5e) = -0.0735758882342884643...
    let repulsive = yukawa_excess(rat(-1, 10), Rat::ONE, 20);
    assert!(repulsive.lo <= repulsive.hi);
    assert!(
        repulsive.lo > Rat::dec("-0.07357588823429")
            && repulsive.hi < Rat::dec("-0.07357588823428")
    );
    assert_eq!(repulsive.lo, -excess.hi);
    assert_eq!(repulsive.hi, -excess.lo);
    let envelope = schwarzschild_envelope(rat(1, 100), 12);
    assert!(envelope.hi < rat(1, 100) && excess.lo > envelope.hi);
    // (1 - delta)^(-1/2) - 1 = delta / 2 + 3 * delta^2 / 8 + ...
    let tiny = schwarzschild_envelope(Rat::dec("1e-6"), 15);
    assert!(tiny.lo > Rat::dec("5.0000037e-7") && tiny.hi < Rat::dec("5.0000038e-7"));
    assert!(tiny.width() <= Rat::dec("1e-15"));
}

#[test]
fn dirac_binding_excess_respects_the_finite_bound() {
    for (n, k) in [(1, 1), (2, 1), (2, 2), (3, 3), (3, 1)] {
        for alpha in [rat(1, 137), rat(1, 10), rat(1, 4), rat(1, 2)] {
            let excess = dirac_binding_excess(n, k, alpha, 13);
            let bound = dirac_bohr_bound(alpha);
            assert!(
                excess.lo >= -rat(1, 1_000_000),
                "({n}, {k}, {alpha}) lower {}",
                excess.lo
            );
            assert!(
                excess.hi <= bound,
                "({n}, {k}, {alpha}) upper {} > {bound}",
                excess.hi
            );
        }
    }
    assert_eq!(dirac_bohr_bound(rat(1, 2)), rat(1, 3));
}

#[test]
fn liv_kernel_and_delay_are_exact() {
    let h0 = Rat::dec("2.25e-18");
    assert_eq!(liv_kernel_const_h(1, Rat::ONE, h0), rat(3, 2) / h0);
    let delay = |e_qg: Rat, s_n| {
        liv_delay_const_h(1, s_n, Rat::int(30), Rat::dec("0.1"), e_qg, Rat::ONE, h0)
    };
    let e_qg = Rat::dec("1.22e19");
    assert_eq!(delay(e_qg, 1), rat(-299, 183));
    assert_eq!(delay(e_qg * Rat::int(10), 1), rat(-299, 1830));
    assert_eq!(delay(e_qg, -1), rat(299, 183));
    assert_eq!(
        liv_delay_const_h(1, 1, Rat::int(30), Rat::int(30), e_qg, Rat::ONE, h0),
        Rat::ZERO
    );

    let r = Rat::dec("-1.20") - delay(e_qg, 1);
    assert_eq!(r, rat(397, 915));
    let (lo, hi) = bounded_chi2_range(r, rat(1, 10), rat(1, 2));
    assert_eq!(
        (lo, hi),
        (Rat::ZERO, rat(1709, 1830).pow(2) * Rat::int(100))
    );
    assert!(quadrature_chi2(r, rat(1, 10), rat(1, 2)) < Rat::int(9) && hi > Rat::int(9));
}

#[test]
fn selection_count_depends_on_stage_order() {
    let m_b = table_column(&json("sn.table.json"), "m_B");
    let (offset, cut) = (Rat::dec("0.012"), Rat::dec("24.5"));
    assert_eq!(truncation_count(&m_b, offset, cut, true), 7);
    assert_eq!(truncation_count(&m_b, offset, cut, false), 6);
}

#[test]
fn generator_is_deterministic() {
    let draw = |seed| {
        let mut g = Gen::new(seed);
        (0..8).map(|_| g.int(-5, 5)).collect::<Vec<_>>()
    };
    assert_eq!(draw(7), draw(7));
    assert_ne!(draw(7), draw(8));
    assert_eq!(seeds().count(), 32);
}
