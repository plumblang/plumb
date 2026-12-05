mod tests {
    use plumb::evaluate::compare::chi_square::*;
    use plumb::evaluate::num::q_from_str;
    use plumb::evaluate::num::q_int;
    use plumb::evaluate::num::q_rat;

    #[test]
    fn encloses_even_and_large_odd_degree_cutoffs() {
        for (dof, lo, hi) in [(2, "5.991464", "5.991465"), (61, "80.232097", "80.232098")] {
            let alpha = q_rat(1, 20);
            let cutoff = critical(dof, &alpha).unwrap();
            assert!(cutoff.lo > q_from_str(lo).unwrap(), "{dof}: {cutoff:?}");
            assert!(cutoff.hi < q_from_str(hi).unwrap(), "{dof}: {cutoff:?}");
            assert!(survival(dof, &(&cutoff.lo / q_int(2))).unwrap().lo > alpha);
            assert!(survival(dof, &(&cutoff.hi / q_int(2))).unwrap().hi < alpha);
        }
    }
}
