mod tests {
    use plumb::check::MemoryStore;
    use plumb::check::elaborate;
    use plumb::domain::{Disposition, Finding, Outcome, RefusalReason};
    use plumb::evaluate::claims::symbolic::*;
    use plumb::evaluate::claims::*;
    use plumb::evaluate::num::{q_one, q_rat, q_zero};
    use plumb::syntax::ast::BinOp;
    use plumb::syntax::span::SourceFile;
    use plumb::syntax::{parser::parse, resolve::resolve_modules};
    use std::collections::{BTreeMap, BTreeSet};
    use std::rc::Rc;

    fn findings(source: &str) -> BTreeMap<String, Finding> {
        let source = SourceFile::new("symbolic_test.plumb", source);
        let parsed = parse(&source);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let (resolved, diagnostics) = resolve_modules(&[parsed.module]);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        let (program, diagnostics) = elaborate(resolved, &[source], &MemoryStore::default());
        assert!(
            diagnostics
                .iter()
                .all(|d| d.severity != plumb::syntax::diag::Severity::Error),
            "{diagnostics:?}"
        );
        program
            .resolved
            .claims
            .iter()
            .map(|(name, claim)| (name.clone(), evaluate_claim(&program, claim)))
            .collect()
    }

    fn assert_class(finding: &Finding, class: &str) {
        assert_eq!(finding.disposition.class_key(), class, "{finding:?}");
    }

    #[test]
    fn sos_certifies_global_and_weighted_polynomials() {
        let results = findings("
claim boxes : forall x in [-1,1], forall y in [-1,1], x^2 + y^2 >= 0 by sos_certificate
claim quadratic : forall x in (-inf,inf), forall y in (-inf,inf), x^2 - 2*x*y + 2*y^2 + 1 >= 1 by sos_certificate
claim coupled : forall x in (-inf,inf), forall y in (-inf,inf), x^4 - 2*x^2*y + y^2 + x^2 >= 0 by sos_certificate
claim interior : forall x in (-inf,inf), forall y in (-inf,inf), x^4 + y^4 - x^2*y^2 + 1/5 > 0 by sos_certificate
claim univariate : forall x in (-inf,inf), x^4 - 4*x + 3 >= 0 by sos_certificate
claim rank : forall x in (-inf,inf), forall y in (-inf,inf), (x^2 - y^2)^2 >= 0 by sos_certificate
claim ray : forall x in [0,inf), x^3 - 3*x + 2 >= 0 by sos_certificate
claim upper_ray : forall x in (-inf,2], forall y in (-inf,inf), x <= 2 + y^2 by sos_certificate
claim interval : forall x in [0,1], x - x^2 >= 0 by sos_certificate
claim cross : forall x in [0,inf), forall y in (-inf,2], 0 <= x*(2-y) by sos_certificate
claim weighted : forall x in [-1,1], forall y in [-1,1], 1 - x^2 - y^2 >= -1 by sos_certificate
claim many : forall x in [-1,1], forall y in [-1,1], forall z in [-1,1], forall w in [-1,1], (x+y)^2 + (z-w)^2 + 1 > 0 by sos_certificate
claim shifted_motzkin : forall x in [-2,2], forall y in [-2,2], x^4*y^2 + x^2*y^4 - 3*x^2*y^2 + 1 + 1/100 >= 0 by sos_certificate
");
        for name in [
            "boxes",
            "quadratic",
            "coupled",
            "interior",
            "univariate",
            "rank",
            "ray",
            "upper_ray",
            "interval",
            "cross",
            "weighted",
            "many",
            "shifted_motzkin",
        ] {
            assert_class(&results[name], "conditional_result");
        }
    }

    #[test]
    fn sos_returns_exact_witnesses_and_fails_closed() {
        let results = findings("
claim interior : forall x in [-1,1], forall y in [-1,1], x^2 + y^2 - 1/2 >= 0 by sos_certificate
claim stationary : forall x in [0,3], (3*x - 4)^2 > 0 by sos_certificate
claim approximate : forall x in [-2,2], forall y in [-2,2], (x^2-2)^2 + (y-1/3)^2 >= 1/100000 by sos_certificate
claim motzkin : forall x in (-inf,inf), forall y in (-inf,inf), x^4*y^2 + x^2*y^4 - 3*x^2*y^2 + 1 >= 0 by sos_certificate
claim nonpolynomial : forall x in [-30 deg,30 deg], sin(x) >= -1 by sos_certificate
claim hole : forall x in [-1,1], x^2/x >= -1 by sos_certificate
claim empty : forall x in (1,1], x^2 >= 0 by sos_certificate
");
        for name in ["interior", "stationary", "approximate"] {
            assert!(
                matches!(
                    results[name].disposition,
                    Disposition::Evaluated {
                        outcome: Outcome::Conflict { kind: EXACT, .. }
                    }
                ),
                "{:?}",
                results[name]
            );
        }
        assert_eq!(results["interior"].measures["value"], "-1/2");
        assert_eq!(results["stationary"].measures["value"], "0");
        for name in ["motzkin", "nonpolynomial", "hole"] {
            assert_class(&results[name], "unresolved");
        }
        assert!(matches!(
            results["empty"].disposition,
            Disposition::Blocked {
                reason: RefusalReason::DomainViolation,
                ..
            }
        ));
    }

    #[test]
    fn sos_verifier_checks_zero_pivots_coefficients_and_strict_slack() {
        let atom = Scalar::Variable("x".into());
        let blocks = [SosBlock {
            factors: vec![],
            basis: vec![Monomial::new(), BTreeMap::from([(atom.clone(), 1)])],
        }];
        let target = Poly::atom(atom);
        let indefinite = [q_zero(), q_zero(), q_rat(1, 2)];
        assert!(verify_sos_certificate(&target, &[], &blocks, &indefinite, false).is_none());
        let identity = [q_one(), q_zero(), q_zero()];
        assert!(verify_sos_certificate(&target, &[], &blocks, &identity, false).is_none());
        let constant = Poly::constant(q_one());
        assert!(verify_sos_certificate(&constant, &[], &blocks, &identity, false).is_some());
        let zero_slack = [q_zero(), q_one(), q_zero(), q_zero()];
        assert!(verify_sos_certificate(&constant, &[], &blocks, &zero_slack, true).is_none());
    }
    #[test]
    fn symbolic_normalizes_circular_identities() {
        let results = findings("
claim pythagorean : forall x in [-180 deg,inf), sin(x)^2 + cos(x)^2 == 1 by exact_symbolic
claim cos_double : forall x in [-180 deg,180 deg], cos(2*x) == cos(x)^2 - sin(x)^2 by exact_symbolic
claim cos_square : forall x in [-180 deg,180 deg], cos(2*x) == 2*cos(x)^2 - 1 by exact_symbolic
claim sin_double : forall x in [-180 deg,180 deg], sin(2*x) == 2*sin(x)*cos(x) by exact_symbolic
claim higher : forall x in [-180 deg,180 deg], sin(x)^4 - cos(x)^4 == sin(x)^2 - cos(x)^2 by exact_symbolic
claim sin_sum : forall x in [-180 deg,180 deg], forall y in [-180 deg,180 deg], sin(x+y) == sin(x)*cos(y) + cos(x)*sin(y) by exact_symbolic
claim cos_difference : forall x in [-180 deg,180 deg], forall y in [-180 deg,180 deg], cos(x-y) == cos(x)*cos(y) + sin(x)*sin(y) by exact_symbolic
claim sin_odd : forall x in [-180 deg,180 deg], sin(-x) == -sin(x) by exact_symbolic
claim cos_even : forall x in [-180 deg,180 deg], cos(-x) == cos(x) by exact_symbolic
claim tan_ratio : forall x in [-30 deg,30 deg], tan(x) == sin(x)/cos(x) by exact_symbolic
claim sin_bound : forall x in [-180 deg,180 deg], sin(x)^2 <= 1 by exact_symbolic
claim cos_bound : forall x in [-180 deg,180 deg], cos(x)^2 <= 1 by exact_symbolic
claim identity_bound : forall x in [-180 deg,180 deg], sin(x)^2 + cos(x)^2 >= 1 by exact_symbolic
");
        for result in results.values() {
            assert_class(result, "conditional_result");
        }
    }

    #[test]
    fn symbolic_normalizes_guarded_exp_and_log_identities() {
        let results = findings("
claim exp_sum : forall x in (-inf,inf), forall y in (-inf,inf), exp(x+y) == exp(x)*exp(y) by exact_symbolic
claim exp_subject : forall x in (-inf,inf), exp(-x) == 1/exp(x) by exact_symbolic
claim exp_multiple : forall x in (-inf,inf), exp(4*x) == exp(x)^4 by exact_symbolic
claim exp_positive : forall x in (-inf,inf), forall y in (-inf,inf), exp(x)*exp(-y) > 0 by exact_symbolic
claim exp_inverse : forall x in (0,10], exp(ln(x)) == x by exact_symbolic
claim exp_logsum : forall x in (0,inf), forall y in (0,inf), exp(ln(x)+ln(y)) == x*y by exact_symbolic
claim log_inverse : forall x in (-inf,inf), forall y in (-inf,inf), ln(exp(x+y)) == x+y by exact_symbolic
claim log_product : forall x in (0,inf), forall y in (0,inf), ln(x*y) == ln(x)+ln(y) by exact_symbolic
claim log_quotient : forall x in (0,inf), forall y in (0,inf), ln(x/y) == ln(x)-ln(y) by exact_symbolic
claim log_power : forall x in (0,inf), ln(x^4) == 4*ln(x) by exact_symbolic
claim log_positive_factors : forall x in (-inf,inf), forall y in (-inf,inf), ln(exp(x)*exp(y)) == x+y by exact_symbolic
");
        for result in results.values() {
            assert_class(result, "conditional_result");
        }
    }

    #[test]
    fn symbolic_finds_conflicts_and_preserves_transcendental_domains() {
        let results = findings("
claim wrong_trig : forall x in [-180 deg,180 deg], sin(x)^2 + cos(x)^2 == 2 by exact_symbolic
claim wrong_exp : forall x in (-inf,inf), forall y in (-inf,inf), exp(x+y) == exp(x)+exp(y) by exact_symbolic
claim log_crossing : forall x in [-1,1], exp(ln(x)) == x by exact_symbolic
claim log_zero : forall x in [0,1], exp(ln(x)) == x by exact_symbolic
claim log_negative : forall x in [-2,-1], forall y in [-2,-1], ln(x*y) == ln(x)+ln(y) by exact_symbolic
claim log_hidden : forall x in [-1,1], 0*ln(x) == 0 by exact_symbolic
claim tan_crossing : forall x in [-100 deg,100 deg], tan(x) == sin(x)/cos(x) by exact_symbolic
claim tan_hidden : forall x in [0 deg,180 deg], 0*tan(x) == 0 by exact_symbolic
claim sqrt_crossing : forall x in [-1,1], sqrt(x)^2 == x by exact_symbolic
");
        for name in ["wrong_trig", "wrong_exp"] {
            assert_class(&results[name], "conflict");
        }
        for name in [
            "log_crossing",
            "log_zero",
            "log_negative",
            "log_hidden",
            "tan_crossing",
            "tan_hidden",
            "sqrt_crossing",
        ] {
            assert_class(&results[name], "unresolved");
        }
    }

    #[test]
    fn scaling_probes_share_values_for_equal_opaque_arguments() {
        let scaled = BTreeSet::new();
        let mut probe = ScalingProbe {
            values: BTreeMap::new(),
            functions: BTreeMap::new(),
            seed: 2,
            scaled: &scaled,
            atoms: BTreeMap::new(),
            bound: Vec::new(),
        };
        let function = Function::Parameter("theory".into(), "f".into());
        let units = plumb::syntax::resolve::resolve_modules(&[]).0.units;
        let sqrt = |n| Scalar::builtin(&units, "sqrt", vec![Scalar::int(n)]);
        let first = probe.opaque(&function, &[sqrt(8)]).unwrap();
        let equivalent = Scalar::binary(BinOp::Mul, Scalar::int(2), sqrt(2));
        assert_eq!(probe.opaque(&function, &[equivalent]), Some(first.clone()));
        assert_ne!(probe.opaque(&function, &[sqrt(3)]), Some(first));
    }

    #[test]
    fn scalars_order_by_variant_then_exact_value() {
        let x = Rc::new(Scalar::Variable("x".into()));
        let ordered = [
            Scalar::Number(q_rat(-7, 3)),
            Scalar::Number(q_zero()),
            Scalar::Number(q_rat(1, 3)),
            Scalar::Number(q_rat(1, 2)),
            Scalar::Number(q_one()),
            Scalar::Variable("a".into()),
            Scalar::Sum(x.clone(), Rc::new(Scalar::int(1))),
            Scalar::Sum(x.clone(), Rc::new(Scalar::int(2))),
            Scalar::Product(Rc::new(Scalar::int(1)), x.clone()),
            Scalar::Unsupported,
        ];
        for (i, a) in ordered.iter().enumerate() {
            for (j, b) in ordered.iter().enumerate() {
                assert_eq!(a.cmp(b), i.cmp(&j), "{a:?} vs {b:?}");
            }
        }
        let unshared = Scalar::Sum(
            Rc::new(Scalar::Variable("x".into())),
            Rc::new(Scalar::int(1)),
        );
        assert_eq!(unshared.cmp(&ordered[6]), std::cmp::Ordering::Equal);
    }
}
