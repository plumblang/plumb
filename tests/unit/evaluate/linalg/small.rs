mod tests {
    use plumb::evaluate::linalg::small::*;
    use plumb::evaluate::num::Interval;
    use plumb::evaluate::num::q_int;
    use plumb::evaluate::num::q_one;
    #[test]
    fn inverse_contains_endpoint_inverses_and_refuses_singularity() {
        let n = Interval::new(q_int(3), q_int(5));
        let boxed = inverse(&[vec![n]]).unwrap();
        assert!(boxed[0][0].lo <= q_one() / q_int(5) && boxed[0][0].hi >= q_one() / q_int(3));
        assert!(inverse(&[vec![Interval::new(-q_one(), q_one())]]).is_none());
        assert_eq!(
            inverse_inflation(&(q_one() / q_int(4)), &q_one()),
            Some((q_int(4) / q_int(5), q_int(4) / q_int(3)))
        );
        assert!(inverse_inflation(&q_one(), &q_one()).is_none());
    }
}
