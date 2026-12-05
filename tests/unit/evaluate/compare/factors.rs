mod tests {
    use plumb::domain::Factor;
    use plumb::domain::IntervalBound;
    use plumb::domain::RefusalReason;
    use plumb::evaluate::compare::factors::*;
    use plumb::evaluate::compare::*;

    #[test]
    fn factor_gate_rejects_absent_or_invalid_defect_certificates() {
        let json = serde_json::json!({
            "fit":"source", "view":"p", "axes":[], "mean":[], "cov_stat":[],
            "nuisance_loadings":{}, "bounded_responses":{},
            "residual_constrained_systematics":[], "included_nuisances":[],
            "chi2_min":{"lo":"0","hi":"0"}, "dof":0, "affine":true,
            "validity_domain":{}, "gaussianity_defect_bound":null,
            "inputs":{}, "identity":{}, "conditioning":[], "assumptions":{"assumptions":{}}
        });
        let mut factor: Factor = serde_json::from_value(json).unwrap();
        assert!(matches!(
            gate_defect("source.p", &factor),
            Err(Halt::Blocked(RefusalReason::DomainViolation, Some(name), _)) if name == "source.p"
        ));
        for (lo, hi) in [("-1", "2"), ("0", "-1"), ("0", "inf"), ("2", "1")] {
            factor.gaussianity_defect_bound = Some(IntervalBound {
                lo: lo.into(),
                hi: hi.into(),
            });
            assert!(matches!(
                gate_defect("source.p", &factor),
                Err(Halt::Blocked(RefusalReason::DomainViolation, ..))
            ));
        }
    }
}
