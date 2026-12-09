mod tests {
    use num_traits::{Signed, Zero};
    use plumb::domain::data::DenseArtifact;
    use plumb::domain::{ConflictKind, Disposition, Outcome, RefusalReason, UnresolvedReason};
    use plumb::evaluate::compare::validated::*;
    use plumb::evaluate::compare::*;
    use plumb::evaluate::linalg::CertificateSession;
    use plumb::evaluate::linalg::EXACT_LDLT_MAX_N;
    use plumb::evaluate::num::UnitScale;
    use plumb::evaluate::num::{
        INTERVAL_BITS, Interval, q_int, q_one, q_rat, q_zero, with_interval_bits,
    };
    use std::collections::{BTreeMap, BTreeSet};

    fn dense(data: [f64; 4]) -> Noise {
        Noise::Dense(
            DenseArtifact {
                shape: vec![2, 2],
                data: data.into(),
                exact: true,
            }
            .into(),
            String::new(),
        )
    }

    fn run(name: &str, loading: i128) -> ObsRun {
        ObsRun {
            row_units: Vec::new(),
            response_radii: BTreeMap::new(),
            residual_constrained: BTreeSet::new(),
            validated_noise: true,
            unspecified_uncertainty: None,
            rescaled: false,
            name: name.into(),
            scale: UnitScale::one(),
            unit: "1".into(),
            rows: Vec::new(),
            axis_sha: None,
            value_sha: None,
            conditioning: Vec::new(),
            vals: vec![Real::int(0); 2],
            selected: vec![0, 1],
            noise: dense([1., 0.25, 0.25, 1.]),
            shared: Vec::new(),
            boxes: vec![BoxTerm {
                key: "bbn::rate".into(),
                label: "rate".into(),
                bound: Some(q_one()),
                strict: false,
                inner_fraction: q_one(),
                weights: vec![q_int(loading), q_zero()],
            }],
            pending: Vec::new(),
            prims: BTreeMap::new(),
        }
    }

    fn ready<T>(result: Run<T>) -> T {
        match result {
            Ok(value) => value,
            Err(
                Halt::Unresolved(detail)
                | Halt::Blocked(_, _, detail)
                | Halt::Failed(detail)
                | Halt::WorkLimit(detail),
            ) => panic!("{detail}"),
            Err(Halt::DefGuard(failure)) => panic!("{}", failure.detail),
        }
    }

    fn cut<'a>(groups: &'a [usize], cutoff: &'a Interval) -> BoxConstraint<'a> {
        BoxConstraint {
            groups,
            cutoff,
            strict: false,
            marginalize: true,
        }
    }

    #[test]
    fn validated_direct_comparison_uses_attained_scores_for_systematics_limits() {
        use plumb::check::MemoryStore;
        use plumb::check::elaborate;
        use plumb::syntax::diag::Severity;
        use plumb::syntax::span::{FileId, SourceFile};
        use plumb::syntax::{parser::parse, resolve::resolve_modules};
        use sha2::{Digest, Sha256};

        let rows: Vec<_> = (0..=EXACT_LDLT_MAX_N)
            .map(|i| serde_json::json!({
                "id": format!("r{i}"), "role": "probe", "unit": "m", "coordinate": format!("z={i}")
            }))
            .collect();
        let axes = serde_json::json!({
            "schema_version": "plumb.axis_manifest/v1", "id": "ax", "items": rows
        })
        .to_string()
        .into_bytes();
        let mut store = MemoryStore::default();
        store.insert_path("rows", format!("{:x}", Sha256::digest(&axes)), axes);
        let source = SourceFile::with_id(
            FileId(0),
            "case.plumb",
            r#"
role probe: m
artifact ax: Axes from "rows"
measurement closed: Vector[ax, m] {
  value 0 m
  noise gaussian(sigma = 1 m)
  bounded rate: abs(delta) <= 1 m along 1
}
measurement open_box: Vector[ax, m] {
  value 0 m
  noise gaussian(sigma = 1 m)
  bounded rate: abs(delta) < 1 m along 1
}
theory fixed { predict probe(z) = 1 m }
compare limited: closed ~ fixed accept chi2 <= 0 by bounded_gaussian
compare universal: closed ~ fixed accept chi2 <= 260 by bounded_gaussian
compare conflict: closed ~ fixed accept chi2 < 0 by bounded_gaussian
compare straddles: open_box ~ fixed accept chi2 <= 0 by bounded_gaussian
"#,
        );
        let parsed = parse(&source);
        let (resolved, mut diags) = resolve_modules(&[parsed.module]);
        let (program, more) = elaborate(resolved, &[source], &store);
        diags.extend(parsed.diagnostics);
        diags.extend(more);
        let errors: Vec<_> = diags
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .collect();
        assert!(errors.is_empty(), "{errors:?}");
        let findings: BTreeMap<_, _> = program
            .resolved
            .compares
            .values()
            .map(|c| (c.name.as_str(), evaluate_compare(&program, c)))
            .collect();
        assert!(matches!(
            &findings["limited"].disposition,
            Disposition::Evaluated { outcome: Outcome::SystematicsLimited { limited_by, .. } }
                if limited_by == &["closed.rate"]
        ));
        assert!(matches!(
            findings["universal"].disposition,
            Disposition::Evaluated {
                outcome: Outcome::Compared { .. }
            }
        ));
        assert!(matches!(
            findings["conflict"].disposition,
            Disposition::Evaluated {
                outcome: Outcome::Conflict {
                    kind: ConflictKind::CertifiedEnclosure,
                    ..
                }
            }
        ));
        assert!(matches!(
            findings["straddles"].disposition,
            Disposition::Evaluated {
                outcome: Outcome::Unresolved {
                    reason: UnresolvedReason::BoundTooLoose,
                    ..
                }
            }
        ));
    }

    /// Gaussian nuisances local to one run give the exact covariance [[1, 1, 0], [1, 2, 0], [0, 0, 1]],
    /// whose factor has zeros left of the last diagonal.
    fn sparse_exact_run() -> ObsRun {
        let mut run = run("sparse", 1);
        run.noise = Noise::Absent;
        run.vals = vec![Real::int(0); 3];
        run.selected = vec![0, 1, 2];
        run.shared = vec![
            ("a".into(), vec![q_one(), q_one(), q_zero()]),
            ("b".into(), vec![q_zero(), q_one(), q_zero()]),
            ("c".into(), vec![q_zero(), q_zero(), q_one()]),
        ];
        run.boxes[0].weights = vec![q_int(1), q_int(-2), q_rat(1, 3)];
        run
    }

    #[test]
    fn carried_exact_whitening_matches_a_fresh_whitening_bit_for_bit() {
        let prepare = || {
            ready(Blocks::prepare(
                &CertificateSession::default(),
                &[sparse_exact_run()],
                None,
                std::iter::empty(),
            ))
        };
        let exact = vec![vec![Real::int(1), Real::int(2), Real::int(3)]];
        let grams = ready(prepare().grams(exact.clone()));
        assert_eq!(grams[0][0][0], Interval::from_int(11));

        let residuals = || {
            vec![vec![
                Real::Approx(Interval::new(q_rat(-1, 3), q_rat(1, 7))),
                Real::PiPower(q_rat(2, 5), 1),
                Real::Exact(q_rat(5, 9)),
            ]]
        };
        let columns = vec![vec![
            vec![
                Real::PiPower(q_rat(1, 4), -1),
                Real::Exact(q_rat(-3, 2)),
                Real::Approx(Interval::new(q_rat(1, 9), q_rat(1, 8))),
            ],
            vec![Real::int(0), Real::Exact(q_rat(7, 4)), Real::int(-1)],
        ]];
        for bits in [INTERVAL_BITS, 160] {
            let carried = prepare();
            ready(carried.grams(exact.clone()));
            let carried = carried.with_bounded_columns(&columns, "taylor");
            let uncached = prepare().with_bounded_columns(&columns, "taylor");
            let (carried, uncached) = with_interval_bits(bits, || {
                (
                    ready(carried.grams(residuals())),
                    ready(uncached.grams(residuals())),
                )
            });
            assert_eq!(carried, uncached);
            assert_eq!(carried[0].len(), 4);
        }
    }

    #[test]
    fn dense_signed_response_admits_one_interior_offset_for_both_cuts() {
        let runs = [run("deuterium", 1), run("helium", -1)];
        let blocks = ready(Blocks::prepare(
            &CertificateSession::default(),
            &runs,
            None,
            std::iter::empty(),
        ));
        let grams = ready(blocks.grams(vec![
            vec![Real::int(-1), Real::int(0)],
            vec![Real::Exact(q_rat(1, 2)), Real::int(0)],
        ]));
        let budget = Interval::point(q_rat(1, 10));
        for group in 0..2 {
            let range = ready(blocks.range(&grams, [group].into_iter(), true));
            assert!(range.lo < budget.lo && range.hi > budget.hi);
        }
        let result = ready(blocks.check_shared_box_feasibility(
            &grams,
            &[cut(&[0], &budget), cut(&[1], &budget)],
            &[0, 1],
            true,
        ));
        let BoxFeasibility::Feasible {
            offsets,
            scores,
            joint,
        } = result
        else {
            panic!("both blocks accept the offset 3/4")
        };
        assert_eq!(offsets, BTreeMap::from([("bbn::rate".into(), q_rat(3, 4))]));
        let expected = q_rat(1, 15);
        for score in &scores {
            assert!(score.lo <= expected && expected <= score.hi && score.hi <= budget.lo);
        }
        let total = q_rat(2, 15);
        assert!(joint.lo <= total && total <= joint.hi);
        assert!(joint.hi < q_rat(1, 5));
    }

    #[test]
    fn individually_feasible_cuts_exclude_opposite_halves_of_the_shared_box() {
        let runs = [run("a", 1), run("b", -1)];
        let blocks = ready(Blocks::prepare(
            &CertificateSession::default(),
            &runs,
            None,
            std::iter::empty(),
        ));
        let grams = ready(blocks.grams(vec![vec![Real::int(-1), Real::int(0)]; 2]));
        let budget = Interval::point(q_rat(1, 4));
        for (i, endpoint) in [(0, q_one()), (1, -q_one())] {
            let g = ready(blocks.effective_gram(&grams, [i].into_iter(), true));
            let (score, _) = box_polynomial(&g, &[Interval::point(endpoint.clone())]);
            assert!(score.hi <= budget.lo);
            let result = ready(blocks.check_shared_box_feasibility(
                &grams,
                &[cut(&[i], &budget)],
                &[i],
                true,
            ));
            let BoxFeasibility::Feasible { offsets, .. } = result else {
                panic!("block {i} accepts its own endpoint")
            };
            assert_eq!(offsets["bbn::rate"].signum(), endpoint);
        }
        assert!(matches!(
            ready(blocks.check_shared_box_feasibility(
                &grams,
                &[cut(&[0], &budget), cut(&[1], &budget)],
                &[0, 1],
                true,
            )),
            BoxFeasibility::Infeasible
        ));
    }

    #[test]
    fn one_block_can_exclude_the_entire_box() {
        let blocks = ready(Blocks::prepare(
            &CertificateSession::default(),
            &[run("a", 1)],
            None,
            std::iter::empty(),
        ));
        let grams = ready(blocks.grams(vec![vec![Real::int(-4), Real::int(0)]]));
        let budget = Interval::from_int(9);
        let extrema = ready(blocks.extrema(&grams, [0].into_iter(), true));
        assert!(extrema.min.lo > budget.hi);
        assert!(matches!(
            ready(blocks.check_shared_box_feasibility(&grams, &[cut(&[0], &budget)], &[0], true,)),
            BoxFeasibility::Infeasible
        ));
    }

    #[test]
    fn indefinite_midpoint_encloses_rank_deficient_quadratic_extrema() {
        let one = Interval::from_int(1);
        let negative = one.neg();
        let uncertain = Interval::new(q_one(), q_int(2));
        let gram = [
            vec![one.clone(), negative.clone(), negative.clone()],
            vec![negative.clone(), one.clone(), uncertain.clone()],
            vec![negative, uncertain, one],
        ];
        let bounds = ready(box_extrema(&gram, None));
        // All exact entries can be one in magnitude, giving (1 - x - y)^2.
        assert!(bounds.min.lo.is_zero() && bounds.min.hi >= q_zero());
        assert!(bounds.max.lo <= q_int(9) && bounds.max.hi >= q_int(9));
    }

    #[test]
    fn loose_scores_and_inadmissible_endpoints_stay_inconclusive() {
        let mut observation = run("a", 0);
        let memo = CertificateSession::default();
        let prepare = |r: &ObsRun| {
            ready(Blocks::prepare(
                &memo,
                std::slice::from_ref(r),
                None,
                std::iter::empty(),
            ))
        };
        let blocks = prepare(&observation);
        let grams = ready(blocks.grams(vec![vec![
            Real::from_interval(Interval::new(q_one(), q_int(2))),
            Real::int(0),
        ]]));
        assert!(matches!(
            ready(blocks.check_shared_box_feasibility(
                &grams,
                &[cut(&[0], &Interval::from_int(2))],
                &[0],
                true,
            )),
            BoxFeasibility::Inconclusive { node_limit: None }
        ));

        observation.noise = Noise::Sigma(vec![Real::int(1); 2]);
        observation.boxes[0].strict = true;
        observation.boxes[0].weights[0] = q_one();
        let blocks = prepare(&observation);
        let grams = ready(blocks.grams(vec![vec![Real::int(-1), Real::int(0)]]));
        let budget = Interval::from_int(0);
        let cuts = [cut(&[0], &budget)];
        assert!(matches!(
            ready(blocks.check_shared_box_feasibility(&grams, &cuts, &[0], true)),
            BoxFeasibility::Inconclusive {
                node_limit: Some(MAX_SHARED_BOX_NODES),
            }
        ));
        let strict_cut = [BoxConstraint {
            strict: true,
            ..cut(&[0], &budget)
        }];
        assert!(matches!(
            ready(blocks.check_shared_box_feasibility(&grams, &strict_cut, &[0], true)),
            BoxFeasibility::Infeasible
        ));
    }

    #[test]
    fn box_limit_is_configurable_and_preserves_covariance_refusals() {
        let memo = CertificateSession::default();
        let mut observation = run("a", 1);
        for i in 1..=MAX_BOX_DIMENSIONS {
            let mut term = observation.boxes[0].clone();
            term.key = format!("rate{i}");
            observation.boxes.push(term);
        }
        let prepare =
            |r: &ObsRun| Blocks::prepare(&memo, std::slice::from_ref(r), None, std::iter::empty());
        assert!(matches!(
            prepare(&observation),
            Err(Halt::WorkLimit(detail)) if detail.contains("max_box_dimensions")
        ));
        let blocks = ready(Blocks::prepare_with_box_limit(
            &memo,
            std::slice::from_ref(&observation),
            None,
            std::iter::empty(),
            MAX_BOX_DIMENSIONS + 1,
        ));
        let grams = ready(blocks.grams(vec![vec![Real::int(0); 2]]));
        let range = ready(blocks.range(&grams, [0].into_iter(), true));
        assert!(range.lo.is_zero() && range.hi >= q_int(121));
        observation.noise = dense([1., 2., 2., 1.]);
        assert!(matches!(
            prepare(&observation),
            Err(Halt::Blocked(
                RefusalReason::NonPositiveDefiniteCovariance,
                ..
            ))
        ));
    }
}
