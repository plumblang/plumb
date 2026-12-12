mod tests {
    use plumb::check::{MemoryStore, check};
    use plumb::domain::data::rational::q_from_str;
    use plumb::domain::{Disposition, Outcome, UnresolvedReason};
    use plumb::evaluate::claims::analytic::*;
    use plumb::evaluate::claims::*;
    use plumb::evaluate::num::INTERVAL_BITS;
    use plumb::evaluate::num::with_interval_attempt;
    use plumb::evaluate::num::{q_int, q_one, q_rat, q_zero};
    use plumb::syntax::ast::CmpOp;
    use plumb::syntax::span::SourceFile;
    use std::collections::BTreeMap;
    use std::rc::Rc;

    #[test]
    fn interval_claim_retries_cancellation_and_quadrature_conflict() {
        let source = r#"
def e_lower = 2.71828182845904523536028747135266249775724709369995
def e_near = 2.718281828459045235360287471352662497757247093699959574966967627724076630353547594571382178525166427427466391932003059921817413596629043573
claim cancellation: exp(1) - e_lower > 0 by interval_enclosure
claim false_integral: integral(x in range(0, 1), exp(1) * x^2) < e_lower / 3 by certified_quadrature
claim beyond_cap: abs(exp(1) - e_near) < 1e-125 by interval_enclosure
claim singular: integral(x in range(0, 1), 1 / x) > 0 by certified_quadrature
"#;
        let report = check(
            &[SourceFile::new("precision.plumb", source)],
            &MemoryStore::default(),
        );
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        let cancel = &report.findings["cancellation"];
        assert_eq!(cancel.disposition.class_key(), "conditional_result");
        assert!(
            q_from_str(&cancel.measures["value"].as_interval().unwrap().lo).unwrap() > q_zero()
        );
        assert!(matches!(
            report.findings["false_integral"].disposition,
            Disposition::Evaluated {
                outcome: Outcome::Conflict {
                    kind: ENCLOSURE,
                    ..
                }
            }
        ));
        for name in ["beyond_cap", "singular"] {
            assert!(matches!(
                report.findings[name].disposition,
                Disposition::Evaluated {
                    outcome: Outcome::Unresolved {
                        reason: UnresolvedReason::BoundTooLoose,
                        ..
                    }
                }
            ));
        }
        assert!(report.findings["singular"].measures.is_empty());
        assert!(
            q_from_str(
                &report.findings["beyond_cap"].measures["value"]
                    .as_interval()
                    .unwrap()
                    .hi
            )
            .unwrap()
                < q_from_str("1e-110").unwrap()
        );
    }

    fn integral_bound(function: Function, bound: Scalar) -> Problem {
        Problem {
            bounds: vec![],
            comparison: Comparison {
                first: Scalar::Integral {
                    variable: "x".into(),
                    lo: Rc::new(Scalar::Number(q_zero())),
                    hi: Rc::new(Scalar::Number(q_one())),
                    body: Rc::new(Scalar::Call(function, vec![Scalar::Variable("x".into())])),
                },
                links: vec![(CmpOp::Lt, bound)],
                first_is_mod: false,
            },
        }
    }

    #[test]
    fn tighter_quadrature_resolves_non_polynomial_conflict() {
        let problem = integral_bound(
            Function::Exp,
            Scalar::Difference(
                Rc::new(Scalar::Call(Function::Exp, vec![Scalar::Number(q_one())])),
                Rc::new(Scalar::Number(q_one() + q_from_str("1e-15").unwrap())),
            ),
        );
        let (baseline, capped) = with_interval_attempt(INTERVAL_BITS, || {
            interval_comparison_attempt(
                true,
                &problem.comparison,
                &[],
                &BTreeMap::new(),
                &mut Measures::new(),
            )
        });
        assert!(matches!(
            baseline,
            Some(Disposition::Evaluated {
                outcome: Outcome::Unresolved {
                    reason: UnresolvedReason::BoundTooLoose,
                    ..
                }
            })
        ));
        assert!(!capped);
        assert!(matches!(
            interval_claim(true, &[problem], &mut Measures::new()),
            Some(Disposition::Evaluated {
                outcome: Outcome::Conflict {
                    kind: ENCLOSURE,
                    ..
                }
            })
        ));
    }

    #[test]
    fn capped_quadrature_keeps_the_baseline_enclosure() {
        let problem = integral_bound(Function::Sqrt, Scalar::Number(q_rat(2, 3)));
        let mut baseline_measures = Measures::new();
        let (baseline, capped) = with_interval_attempt(INTERVAL_BITS, || {
            interval_comparison_attempt(
                true,
                &problem.comparison,
                &[],
                &BTreeMap::new(),
                &mut baseline_measures,
            )
        });
        assert!(capped);
        assert!(matches!(
            baseline,
            Some(Disposition::Evaluated {
                outcome: Outcome::Unresolved {
                    reason: UnresolvedReason::BoundTooLoose,
                    ..
                }
            })
        ));
        let mut measures = Measures::new();
        assert_eq!(interval_claim(true, &[problem], &mut measures), baseline);
        assert_eq!(measures, baseline_measures);
    }

    #[test]
    fn capped_quadrature_retry_preserves_the_tight_baseline_enclosure() {
        let integral = Scalar::Integral {
            variable: "x".into(),
            lo: Rc::new(Scalar::Number(q_zero())),
            hi: Rc::new(Scalar::Number(q_one())),
            body: Rc::new(Scalar::Quotient(
                Rc::new(Scalar::Number(q_one())),
                Rc::new(Scalar::Sum(
                    Rc::new(Scalar::Variable("x".into())),
                    Rc::new(Scalar::Number(q_rat(1, 100_000))),
                )),
            )),
        };
        let target = Scalar::Call(Function::Ln, vec![Scalar::Number(q_int(100_001))]);
        let problem = Problem {
            bounds: vec![],
            comparison: Comparison {
                first: Scalar::Call(
                    Function::Abs,
                    vec![Scalar::Difference(Rc::new(integral), Rc::new(target))],
                ),
                links: vec![(CmpOp::Lt, Scalar::Number(q_rat(1, 10_000_000_000_000)))],
                first_is_mod: false,
            },
        };
        let mut baseline_measures = Measures::new();
        let (baseline, capped) = with_interval_attempt(INTERVAL_BITS, || {
            interval_comparison_attempt(
                true,
                &problem.comparison,
                &[],
                &BTreeMap::new(),
                &mut baseline_measures,
            )
        });
        assert!(!capped);
        assert!(matches!(
            baseline,
            Some(Disposition::Evaluated {
                outcome: Outcome::Unresolved {
                    reason: UnresolvedReason::BoundTooLoose,
                    ..
                }
            })
        ));

        let mut measures = Measures::new();
        assert_eq!(interval_claim(true, &[problem], &mut measures), baseline);
        let (lo, hi) = measures["value"]
            .as_interval()
            .unwrap()
            .rationals()
            .unwrap();
        assert!(hi - lo < q_rat(1, 10_000_000_000));
        assert_eq!(measures, baseline_measures);
    }

    #[test]
    fn quadrature_certifies_kink_and_oscillatory_bounds() {
        let source = r#"
claim kink: integral(x in range(0, 1), abs(x - 1/3)) > 5/18 - 1/1000 by certified_quadrature
claim oscillatory: integral(x in range(0, 1), sin(300 rad * x)) < 1 by certified_quadrature
"#;
        let report = check(
            &[SourceFile::new("quadrature_limits.plumb", source)],
            &MemoryStore::default(),
        );
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        for name in ["kink", "oscillatory"] {
            assert_eq!(
                report.findings[name].disposition.class_key(),
                "conditional_result"
            );
        }
    }

    #[test]
    fn quadrature_certifies_early_distance_and_jhaveri_fluid_ruler() {
        let source = r#"
import std.cosmology.cpl (cpl_chi_integrand, cpl_dm_early)
import std.cosmology.recombination (H100, flrw_light, flrw_q, flrw_vacuum, camb_drag, sound_speed_over_c)
import std.thermo (omega_gamma_of)

def early_distance(): Mpc =
    let x0 = 1 / sqrt(1091) in
    c / H100 * (1 - x0) * integral(u in range(0, 1), cpl_chi_integrand(x0 + (1 - x0) * u, 0.142, 0.00004, 0.31, -0.9, -0.3))

-- Jhaveri et al., arXiv:2604.08530, Tables II–III, at the study's fluid proxy point.
def fluid_shape(a, ac) = 2 / (1 + (a / ac)^(9 / 2))
def fluid_ruler(): Mpc =
    let b = 0.022606 in let bc = 0.149966 in let fc = 0.09 in
    let gamma = omega_gamma_of(2.7255 K) in let light = flrw_light(3.046) in
    let vacuum = flrw_vacuum(0.7087, bc, light, 0) in
    let ac = 1 / (1 + 10^3.54) in let today = fluid_shape(1, ac) in
    let amplitude = fc * flrw_q(ac, bc, light, 0, vacuum) / (ac^4 * (1 - fc * (1 - today))) in
    let drag = 1 / (1 + camb_drag(b, bc)) in
    c / H100 * drag * integral(t in range(0, 1),
        let a = drag * t in
        sound_speed_over_c(a, b, gamma) /
        sqrt(flrw_q(a, bc, light, 0, vacuum) + amplitude * a^4 * (fluid_shape(a, ac) - today)))

claim distance: abs(early_distance() - cpl_dm_early(1090, 0.142, 0.00004, 0.31, -0.9, -0.3)) < 0.005 Mpc
    by certified_quadrature
claim fluid_drag: 140.6 Mpc < fluid_ruler() < 140.9 Mpc by certified_quadrature
claim false_fluid_drag: fluid_ruler() < 140.6 Mpc by certified_quadrature
"#;
        let report = check(
            &[SourceFile::new("early_integrals.plumb", source)],
            &MemoryStore::default(),
        );
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        for name in ["distance", "fluid_drag"] {
            let finding = &report.findings[name];
            assert_eq!(
                finding.disposition.class_key(),
                "conditional_result",
                "{name}: {:?}",
                finding.disposition
            );
        }
        assert!(matches!(
            report.findings["false_fluid_drag"].disposition,
            Disposition::Evaluated {
                outcome: Outcome::Conflict {
                    kind: ENCLOSURE,
                    ..
                }
            }
        ));
    }
}
