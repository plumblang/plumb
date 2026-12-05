mod tests {
    use plumb::evaluate::compare::consistency::ellipsoid::*;
    use plumb::evaluate::num::{Interval, q_int, q_one, q_zero};
    #[test]
    fn residual_box_dual_separates_only_disjoint_ellipsoids() {
        let c = vec![vec![q_int(2), q_one()], vec![q_one(), q_int(2)]];
        let separated = [
            Interval::new(q_int(3), q_int(4)),
            Interval::new(q_int(3), q_int(4)),
        ];
        let lo = dual_lower(&c, &separated, &[]).unwrap();
        assert!(lo > q_int(5) && lo <= q_int(6));
        let touching = [
            Interval::new(q_zero(), q_int(4)),
            Interval::new(q_zero(), q_int(4)),
        ];
        assert_eq!(dual_lower(&c, &touching, &[]), Some(q_zero()));
    }

    #[test]
    fn bounded_offsets_subtract_their_exact_support() {
        let c = vec![vec![q_one()]];
        let r = [Interval::new(q_int(3), q_int(4))];
        // min (r - d)^2 over r in [3, 4] and |d| <= 1 is 4, attained by the dual.
        assert_eq!(dual_lower(&c, &r, &[vec![q_one()]]), Some(q_int(4)));
        assert_eq!(dual_lower(&c, &r, &[vec![q_int(3)]]), Some(q_zero()));
        // One offset with opposite responses on two rows has a minimum of 8 at d = 0. The
        // exact support certifies 6, where the per-row hull [1, 3]^2 would give only 2.
        let c = vec![vec![q_one(), q_zero()], vec![q_zero(), q_one()]];
        let r = [Interval::point(q_int(2)), Interval::point(q_int(2))];
        let lower = dual_lower(&c, &r, &[vec![q_one(), -q_one()]]).unwrap();
        assert!(lower >= q_int(6) && lower <= q_int(8));
    }
}
