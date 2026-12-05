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
        let lo = dual_lower(&c, &separated).unwrap();
        assert!(lo > q_int(5) && lo <= q_int(6));
        let touching = [
            Interval::new(q_zero(), q_int(4)),
            Interval::new(q_zero(), q_int(4)),
        ];
        assert_eq!(dual_lower(&c, &touching), Some(q_zero()));
    }
}
