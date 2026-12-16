mod ellipsoid;

mod tests {
    use crate::support::bounds;
    use num_traits::Signed;
    use plumb::check::{MemoryStore, check, check_with_modules};
    use plumb::domain::ConflictKind;
    use plumb::domain::Disposition;
    use plumb::domain::EvidenceMethod;
    use plumb::domain::Finding;
    use plumb::domain::Outcome;
    use plumb::domain::RefusalReason;
    use plumb::domain::UnresolvedReason;
    use plumb::evaluate::compare::Real;
    use plumb::evaluate::compare::consistency::*;
    use plumb::evaluate::compare::eval::{Ctx, Env, Ev, V};
    use plumb::evaluate::num::Interval;
    use plumb::evaluate::num::Q;
    use plumb::evaluate::num::QuadTolerance;
    use plumb::evaluate::num::UnitScale;
    use plumb::evaluate::num::q_canonical;
    use plumb::evaluate::num::q_int;
    use plumb::evaluate::num::q_one;
    use plumb::evaluate::num::q_rat;
    use plumb::evaluate::num::q_zero;
    use plumb::syntax::diag::Severity;
    use plumb::syntax::span::SourceFile;
    use sha2::{Digest, Sha256};
    use std::collections::BTreeMap;

    #[test]
    fn shared_singleton_survives_the_hitting_set_search_cap() {
        let cores = ['a', 'b'].map(|group| {
            (0..4095)
                .map(|i| format!("obs.{group}{i:04}"))
                .chain([String::from("obs.z")])
                .collect()
        });
        let hits = assumption_hitting_sets(&cores);
        assert!(!hits.complete);
        assert_eq!(hits.sets.first().unwrap(), &["obs.z"]);
        assert!(
            hits.sets[1..]
                .iter()
                .all(|set| !set.iter().any(|id| id == "obs.z"))
        );
    }

    const AFFINE: &str = r#"
assumption a.x : calibration
assumption a.y : calibration
assumption a.sum : statistical
assumption a.unrelated : calibration
assumption t.linearity : mathematical
assumption stat.judgment : statistical

role x : Dimensionless
measurement obs_x : x as Dimensionless {
  value 0
  noise gaussian(sigma = 1) assuming a.x
}
role y : Dimensionless
measurement obs_y : y as Dimensionless {
  value 0
  noise gaussian(sigma = 1) assuming a.y
}
role sum_role : Dimensionless
measurement obs_sum : sum_role as Dimensionless {
  value 6
  noise gaussian(sigma = 1) assuming a.sum
}
role anchor : Dimensionless
measurement obs_anchor : anchor as Dimensionless {
  value 0
  noise gaussian(sigma = 1) assuming a.unrelated
}

theory network {
  param x : Dimensionless
  param y : Dimensionless
  param scale : Dimensionless
  def linear_sum = scale * (x + y)
  assume t.linearity
  predict x = x
  predict y = y
  predict sum_role = linear_sum
  predict anchor = 0
}

compare agreement : obs_x, obs_y, obs_sum, obs_anchor ~ network
  at x in [-2, 6], y in [-2, 6], scale = 1
  accept chi2 <= 1
  assuming stat.judgment
  by consistency_graph
"#;

    const SINGLE: &str = r#"
role demo : Dimensionless
measurement obs : demo as Dimensionless {
  value 3
  noise gaussian(sigma = 1)
}
theory model {
  param theta : Dimensionless
  predict demo = theta
}
compare agreement : obs ~ model.demo
  at theta = 0
  accept chi2 <= 1
  by consistency_graph
"#;

    const NONLINEAR: &str = r#"
role h : km/s/Mpc
measurement obs_h : h as km/s/Mpc {
  value 1 km/s/Mpc
  noise gaussian(sigma = 0.1 km/s/Mpc)
}
role rd : Mpc
measurement obs_rd : rd as Mpc {
  value 1 Mpc
  noise gaussian(sigma = 0.1 Mpc)
}
role product : km/s
measurement obs_product : product as km/s {
  value 3 km/s
  noise gaussian(sigma = 0.1 km/s)
}
role anchor : Dimensionless
measurement obs_anchor : anchor as Dimensionless {
  value 0
  noise gaussian(sigma = 1)
}

def times(x : km/s/Mpc, y : Mpc) : km/s = x * y
theory network {
  param H0 : km/s/Mpc
  param r_d : Mpc
  def model_product = times(H0, r_d)
  predict h = H0
  predict rd = r_d
  predict product = model_product
  predict anchor = 0
}

compare agreement : obs_h, obs_rd, obs_product, obs_anchor ~ network
  at H0 in [0 km/s/Mpc, 4 km/s/Mpc], r_d in [0 Mpc, 4 Mpc]
  accept chi2 <= 1
  by consistency_graph
"#;

    fn checked_finding(report: plumb::check::Report) -> Finding {
        let errors: Vec<_> = report
            .diagnostics
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .collect();
        assert!(errors.is_empty(), "{errors:#?}");
        report.findings.get("agreement").unwrap().clone()
    }

    fn run(src: &str) -> Finding {
        checked_finding(check(
            &[SourceFile::new("network.plumb", src)],
            &MemoryStore::default(),
        ))
    }

    fn run_with_budget(src: &str, search: &SearchBudget) -> Finding {
        run_with_budget_and_store(src, search, &MemoryStore::default())
    }

    #[test]
    fn reader_probes_do_not_turn_interval_width_into_a_variation_proof() {
        use plumb::evaluate::compare::ComparisonMemo;
        use plumb::evaluate::roles::compare_plan;
        use readers::{ReaderDomain, ReaderGoal, Reads};

        for (body, deferred, varies) in [
            ("theta / (1 + area)", false, true),
            ("sqrt(2) / (2 + theta + area)", false, true),
            ("theta / (1 + theta + root)", false, true),
            (
                "sqrt(2) / (3 + certified_root(u in range(-1,1), u-theta/2)
                             - certified_root(v in range(-1,1), v-theta/2))",
                true,
                false,
            ),
            ("theta + area", false, true),
            ("area - theta", false, true),
            ("theta * area", true, true),
            ("area / (2 + theta)", true, true),
            ("theta * root", true, false),
            ("root / (2 + theta)", true, false),
        ] {
            let source = SINGLE
                .replace("theta : Dimensionless", "theta in [-1,1]")
                .replace(
                    "predict demo = theta",
                    &format!(
                        "def root = certified_root(t in range(-1, 1), t)
                     def area = integral(u in range(0, 1), exp(u))
                     predict demo = {body}"
                    ),
                );
            let prepared = plumb::check::prepare(
                &[SourceFile::new("network.plumb", &source)],
                &BTreeMap::new(),
                &MemoryStore::default(),
                None,
            )
            .unwrap();
            let program = &prepared.program;
            let compare = &program.resolved.compares["agreement"];
            let plan = compare_plan(&program.resolved, Some(program), compare)
                .unwrap()
                .unwrap();
            let wanted = ["theta"].into();
            let fixed = BTreeMap::new();
            let domain = ReaderDomain::new(program, plan.theory.unwrap(), &fixed, &wanted).unwrap();
            let certificates = Default::default();
            let memo = ComparisonMemo::new(&certificates);
            let read =
                |goal| Reads::for_observation(program, &plan, compare, &memo, Some(&domain), goal);
            let probe = read(ReaderGoal::Probe(&wanted));
            assert_eq!(probe.deferred, deferred, "{body}");
            assert!(probe.confirmed.is_empty(), "{body}");
            assert_eq!(probe.uncertain.contains("theta"), !deferred, "{body}");
            let activity = read(ReaderGoal::Activity(&wanted));
            assert!(!activity.deferred, "{body}");
            assert_eq!(
                activity.confirmed.contains("theta") || activity.uncertain.contains("theta"),
                varies,
                "{body}"
            );
            let full = read(ReaderGoal::Surplus(&wanted));
            assert_eq!(full.confirmed.contains("theta"), varies, "{body}");
            assert!(full.uncertain.is_empty(), "{body}");
        }
    }

    fn run_with_budget_and_store(src: &str, search: &SearchBudget, store: &MemoryStore) -> Finding {
        let prepared = plumb::check::prepare(
            &[SourceFile::new("network.plumb", src)],
            &BTreeMap::new(),
            store,
            None,
        )
        .unwrap();
        evaluate_consistency_graph_with_budget(
            &prepared.program,
            &prepared.program.resolved.compares["agreement"],
            search,
        )
    }

    const DENSE_ARTIFACTS: &str = r#"
role demo : Dimensionless
artifact axis : Axes from "axes.json" rows 2
artifact cov : CSV layout count_prefixed delimiter " " from "cov.csv" axes axis, axis
"#;

    fn dense_store(cross_covariance: &str) -> MemoryStore {
        let axes = br#"{"schema_version":"plumb.axis_manifest/v1","id":"axes","items":[{"id":"a","role":"demo","unit":"1","coordinate":""},{"id":"b","role":"demo","unit":"1","coordinate":""}]}"#;
        let cov = format!("2\n1\n{cross_covariance}\n{cross_covariance}\n1\n").into_bytes();
        let mut store = MemoryStore::default();
        for (path, bytes) in [("axes.json", axes.to_vec()), ("cov.csv", cov)] {
            store.insert_path(path, format!("{:x}", Sha256::digest(&bytes)), bytes);
        }
        store
    }

    fn dense_shared_rate_source(second_loading: i32) -> String {
        format!(
            "{DENSE_ARTIFACTS}
            bounded nuclear_rate : abs(delta) <= 1
            theory model {{
                param theta : Dimensionless
                predict demo = theta
            }}
            measurement helium : Vector[axis, Dimensionless] {{
                value 1
                shared nuclear_rate along 1
                noise gaussian(cov = cov)
            }}
            measurement deuterium : Vector[axis, Dimensionless] {{
                value 1
                shared nuclear_rate along {second_loading}
                noise gaussian(cov = cov)
            }}
            compare agreement : helium, deuterium ~ model
                at theta = 0
                accept helium.chi2 <= 1/4
                accept deuterium.chi2 <= 1/4
                by consistency_graph"
        )
    }

    #[test]
    fn dense_shared_rate_shift_certifies_a_witness_inside_the_box() {
        let source = dense_shared_rate_source(1);
        let search = SearchBudget::default();
        let store = dense_store("0.2");
        let nominal = run_with_budget_and_store(
            &source.replace("shared nuclear_rate along 1", ""),
            &search,
            &store,
        );
        assert_eq!(nominal.disposition.class_key(), "conflict", "{nominal:?}");
        let finding = run_with_budget_and_store(&source, &search, &store);
        assert!(
            matches!(
                &finding.disposition,
                Disposition::Evaluated { outcome: Outcome::SystematicsLimited { limited_by, .. } }
                    if limited_by == &["nuclear_rate"]
            ),
            "{finding:?}"
        );
        assert!(number(&finding, "chi2_no_sys.lo") > q_rat(1, 2));
        let shift = finding
            .measures
            .keys()
            .find(|key| key.starts_with("witness.systematic_fraction."))
            .unwrap();
        let shift = number(&finding, shift);
        assert!(shift > q_zero() && shift <= q_one());
        assert_eq!(finding.measures["witness.theta"], "0");
        for group in ["helium", "deuterium"] {
            assert!(number(&finding, &format!("{group}.chi2.hi")) <= q_rat(1, 4));
        }
        assert!(bounds(&finding, "chi2").hi <= q_rat(1, 2));
    }

    #[test]
    fn dense_blocks_with_opposite_loadings_exclude_every_shared_offset() {
        let source = dense_shared_rate_source(-1);
        let search = SearchBudget::default();
        let store = dense_store("0.2");
        for group in ["helium", "deuterium"] {
            let single_cuts = source.replace(
                "accept helium.chi2 <= 1/4\n                accept deuterium.chi2 <= 1/4",
                &format!("accept {group}.chi2 <= 1/4"),
            );
            let single = run_with_budget_and_store(&single_cuts, &search, &store);
            assert_eq!(
                single.disposition.class_key(),
                "systematics_limited",
                "{single:?}"
            );
        }
        let finding = run_with_budget_and_store(&source, &search, &store);
        assert!(
            matches!(
                &finding.disposition,
                Disposition::Evaluated {
                    outcome: Outcome::Conflict { kind: ConflictKind::CertifiedEnclosure, witness, .. }
                } if witness.contains("no shared bounded offsets")
            ),
            "{finding:?}"
        );
        assert!(bounds(&finding, "chi2").lo > q_rat(1, 2));
        assert!(bounds(&finding, "chi2").hi >= q_rat(10, 3));
        assert!(!finding.measures.contains_key("search.exhausted_cap"));
    }

    #[test]
    fn dense_scoped_witness_cannot_marginalize_a_shared_gaussian_separately() {
        let source = dense_shared_rate_source(-1)
            .replace(
                "bounded nuclear_rate",
                "nuisance calibration : Dimensionless ~ gaussian(sigma = 10)\n            bounded nuclear_rate",
            )
            .replace("shared nuclear_rate along 1", "shared calibration along 1\n                shared nuclear_rate along 1")
            .replace("shared nuclear_rate along -1", "shared calibration along -1\n                shared nuclear_rate along -1");
        let search = SearchBudget::default();
        let store = dense_store("0.2");
        let finding = run_with_budget_and_store(&source, &search, &store);
        assert_eq!(finding.disposition.class_key(), "unresolved", "{finding:?}");
        let one_cut = source.replace("accept deuterium.chi2 <= 1/4", "");
        let finding = run_with_budget_and_store(&one_cut, &search, &store);
        assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
    }

    #[test]
    fn dense_shared_rate_keeps_straddle_bounds_and_covariance_refusals() {
        let source = dense_shared_rate_source(1)
            .replace("value 1", "value 2")
            .replace("at theta = 0", "at theta in [-0.01,0]")
            .replace("<= 1/4", "<= 5/3");
        let cap = SearchCap::ValidatedBoxes;
        let search = SearchBudget::default().with_limit(cap, 1).unwrap();
        let finding = run_with_budget_and_store(&source, &search, &dense_store("0.2"));
        assert_exhaustion(&finding, "search", cap, 1, 1);
        assert_eq!(
            finding.measures["search.shared_box.exhausted_cap"],
            "max_shared_box_nodes"
        );
        assert_eq!(finding.measures["search.shared_box.exhausted_limit"], "128");
        assert_eq!(
            finding.measures["search.shared_box.exhausted_progress"],
            "128"
        );
        assert!(bounds(&finding, "chi2").lo <= q_rat(10, 3));
        assert!(bounds(&finding, "chi2").hi >= q_rat(10, 3));
        assert!(!finding.measures.contains_key("witness.theta"));

        let fixed_point = run_with_budget_and_store(
            &source.replace("at theta in [-0.01,0]", "at theta = 0"),
            &SearchBudget::default(),
            &dense_store("0.2"),
        );
        assert!(
            matches!(
                &fixed_point.disposition,
                Disposition::Evaluated {
                    outcome: Outcome::Unresolved {
                        reason: UnresolvedReason::WorkLimit,
                        detail,
                    },
                } if detail.contains("max_shared_box_nodes")
            ),
            "{fixed_point:?}"
        );
        assert_eq!(
            fixed_point.measures["search.shared_box.exhausted_cap"],
            "max_shared_box_nodes"
        );

        let non_pd = run_with_budget_and_store(&source, &search, &dense_store("2.2"));
        assert!(
            matches!(
                non_pd.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::NonPositiveDefiniteCovariance,
                    ..
                }
            ),
            "{non_pd:?}"
        );
        assert!(!non_pd.measures.contains_key("search.exhausted_cap"));
    }

    fn assert_exhaustion(
        finding: &Finding,
        prefix: &str,
        cap: SearchCap,
        limit: usize,
        progress: usize,
    ) {
        assert_eq!(
            finding
                .measures
                .get(&format!("{prefix}.exhausted_cap"))
                .and_then(|v| v.as_str()),
            Some(cap.name()),
            "{finding:?}"
        );
        assert_eq!(
            finding.measures[&format!("{prefix}.exhausted_limit")],
            limit.to_string()
        );
        assert_eq!(
            finding.measures[&format!("{prefix}.exhausted_progress")],
            progress.to_string()
        );
        if prefix == "search" {
            assert!(
                matches!(
                    &finding.disposition,
                    Disposition::Evaluated {
                        outcome: Outcome::Unresolved {
                            reason: UnresolvedReason::WorkLimit,
                            detail,
                        },
                    } if detail.contains(cap.name())
                        && detail.contains(&format!("progress {progress}, limit {limit}"))
                ),
                "{finding:?}"
            );
        }
    }

    fn dense_source() -> String {
        let mut src = String::from(
            "role square: Dimensionless\nrole fixed: Dimensionless\n\
             theory m { param x in [0,4]\n predict square = x^2\n predict fixed = 0 }\n\
             measurement target: square = 1 +- 1\ncorrelated pair: target, pad0 cov 0.5\n",
        );
        let mut observations = vec!["target".to_owned()];
        for i in 0..64 {
            src.push_str(&format!("measurement pad{i}: fixed = 0 +- 1\n"));
            observations.push(format!("pad{i}"));
        }
        src.push_str(&format!(
            "compare agreement: {} ~ m\n accept chi2 <= 0.25\n by consistency_graph\n",
            observations.join(", ")
        ));
        src
    }

    #[test]
    fn validated_box_cap_stops_refinement_but_certifies_queued_boxes() {
        // The dependency problem in x^2 - 2*x needs 19 validated interval boxes, of
        // which only the first 11 are refined.
        let src = dense_source()
            .replace("predict square = x^2", "predict square = x^2 - 2*x")
            .replace("target: square = 1 +- 1", "target: square = -3 +- 1");
        let cap = SearchCap::ValidatedBoxes;
        let reference = run(&src);
        assert_eq!(
            reference.disposition.class_key(),
            "conflict",
            "{reference:?}"
        );
        let search = SearchBudget::default().with_limit(cap, 12).unwrap();
        let conflict = run_with_budget(&src, &search);
        assert!(
            matches!(
                &conflict.disposition,
                Disposition::Evaluated {
                    outcome: Outcome::Conflict {
                        kind: ConflictKind::CertifiedEnclosure,
                        ..
                    }
                }
            ),
            "{conflict:?}"
        );
        assert!(!conflict.measures.contains_key("search.exhausted_cap"));
        assert_eq!(
            conflict.measures["chi2"].as_interval().unwrap().lo,
            reference.measures["chi2"].as_interval().unwrap().lo
        );
        assert!(bounds(&conflict, "chi2").lo > q_rat(1, 4));
        // Below that, Taylor models of the undecided leaves exclude them without new boxes.
        for limit in [11, 8] {
            let search = SearchBudget::default().with_limit(cap, limit).unwrap();
            let escalated = run_with_budget(&src, &search);
            assert_eq!(
                escalated.disposition.class_key(),
                "conflict",
                "{escalated:?}"
            );
            assert!(!escalated.measures.contains_key("search.exhausted_cap"));
            assert_eq!(escalated.measures["search.escalation"], "taylor_model");
            assert!(bounds(&escalated, "chi2").lo > q_rat(1, 4));
        }
    }

    /// The residual x^2 - 2*x - target loses its x = 1 cancellation under interval arithmetic.
    fn margin_source(domain: &str, target: &str, cut: &str) -> String {
        dense_source()
            .replace("x in [0,4]", &format!("x in {domain}"))
            .replace("predict square = x^2", "predict square = x^2 - 2*x")
            .replace(
                "target: square = 1 +- 1",
                &format!("target: square = {target} +- 1"),
            )
            .replace("chi2 <= 0.25", &format!("chi2 <= {cut}"))
    }

    #[test]
    fn a_passing_box_search_recovers_no_margin() {
        let pass = run(&margin_source("[0,4]", "-1", "0.25"));
        assert_eq!(pass.disposition.class_key(), "compared", "{pass:?}");
        assert!(!pass.measures.contains_key("search.margin_recovery"));
    }

    #[test]
    fn a_wide_margin_conflict_keeps_its_interval_bound() {
        let conflict = run(&margin_source("[0,1]", "-30", "9/2"));
        assert_eq!(conflict.disposition.class_key(), "conflict", "{conflict:?}");
        assert!(!conflict.measures.contains_key("search.margin_recovery"));
        // The root box alone clears 9/2 by far, below the true minimum 29^2 * 4/3.
        assert!(bounds(&conflict, "chi2").lo > q_int(1042));
        assert!(bounds(&conflict, "chi2").lo <= q_rat(3364, 3));
    }

    #[test]
    fn a_thin_margin_conflict_recovers_a_taylor_model_lower_bound() {
        // The minimum residual is 2 at x = 1, so chi2 >= 4 * 4/3 = 16/3 under the pad correlation,
        // while the interval leaves stop as soon as they clear 9/2, near 75/16.
        let root = run(&margin_source("[1/2,3/2]", "-3", "9/2"));
        assert_eq!(root.disposition.class_key(), "conflict", "{root:?}");
        assert_eq!(root.measures["search.margin_recovery"], "taylor_model");
        assert!(!root.measures.contains_key("search.escalation"));
        assert!(bounds(&root, "chi2").lo > q_rat(53, 10));
        assert!(bounds(&root, "chi2").lo <= q_rat(16, 3));
        assert!(bounds(&root, "chi2").hi >= q_rat(27, 4));
        // Over [0, 4] the root model straddles the budget, so only the lowest leaves tighten.
        let leaves = run(&margin_source("[0,4]", "-3", "9/2"));
        assert_eq!(leaves.disposition.class_key(), "conflict", "{leaves:?}");
        assert_eq!(leaves.measures["search.margin_recovery"], "taylor_model");
        assert!(bounds(&leaves, "chi2").lo > q_rat(75, 16));
        assert!(bounds(&leaves, "chi2").lo <= q_rat(16, 3));
    }

    #[test]
    fn validated_box_and_exact_branch_caps_resolve_with_audited_overrides() {
        let exact = SINGLE
            .replace("predict demo = theta", "predict demo = theta^2")
            .replace("at theta = 0", "at theta in [0,4]")
            .replace("value 3", "value 1")
            .replace("chi2 <= 1", "chi2 <= 0.25");
        // One validated box is enough once its Taylor model proposes the witness x = 1.
        let cap = SearchCap::ValidatedBoxes;
        let search = SearchBudget::default().with_limit(cap, 1).unwrap();
        let escalated = run_with_budget(&dense_source(), &search);
        assert_eq!(
            escalated.disposition.class_key(),
            "compared",
            "{escalated:?}"
        );
        assert_eq!(escalated.measures["search.budget.max_validated_boxes"], "1");
        assert_eq!(escalated.measures["search.escalation"], "taylor_model");
        assert!(!escalated.measures.contains_key("search.exhausted_cap"));
        assert!(
            !run(&dense_source())
                .measures
                .contains_key("search.budget.max_validated_boxes")
        );
        let cap = SearchCap::BbNodes;
        let search = SearchBudget::default().with_limit(cap, 1).unwrap();
        let tight = run_with_budget(&exact, &search);
        assert_exhaustion(&tight, "search", cap, 1, 1);
        assert_eq!(tight.measures["search.budget.max_bb_nodes"], "1");
        let search = search.with_limit(cap, 2).unwrap();
        let pass = run_with_budget(&exact, &search);
        assert_eq!(pass.disposition.class_key(), "compared", "{pass:?}");
        assert_eq!(pass.measures["search.budget.max_bb_nodes"], "2");
        assert!(!pass.measures.contains_key("search.exhausted_cap"));
        assert!(
            !run(&exact)
                .measures
                .contains_key("search.budget.max_bb_nodes")
        );
    }

    #[test]
    fn nonlinear_search_splits_read_coordinates_before_unused_witness_axes() {
        let source = SINGLE
            .replace(
                "theta : Dimensionless",
                "theta : Dimensionless\n  param spare : Dimensionless",
            )
            .replace("predict demo = theta", "predict demo = theta * (4 - theta)")
            .replace("at theta = 0", "at spare in [0, 4], theta in [0, 4]");
        let search = SearchBudget::default()
            .with_limit(SearchCap::BbNodes, 3)
            .unwrap();
        let pass = run_with_budget(&source.replace("value 3", "value 4"), &search);
        assert_eq!(pass.disposition.class_key(), "compared", "{pass:?}");
        let conflict = run_with_budget(&source.replace("value 3", "value 10"), &search);
        assert_core(&conflict, "obs", 1);
        let refused = run_with_budget(
            &source.replace("accept chi2", "witness spare = 2, theta = 5\n  accept chi2"),
            &search,
        );
        assert!(
            matches!(
                refused.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::DomainViolation,
                    ..
                }
            ),
            "{refused:?}"
        );
    }

    #[test]
    fn gram_sweeps_certify_the_same_correlated_quadratic() {
        let covariance = (0..4)
            .map(|i| (0..4).map(|j| q_int(i128::from(i == j))).collect())
            .collect::<Vec<_>>();
        let base = vec![q_int(2), q_one(), q_zero(), q_zero()];
        let columns = vec![
            vec![q_one(), q_one(), q_zero(), q_zero()],
            vec![q_one(), q_zero(), q_zero(), q_zero()],
        ];
        let inside = vec![Interval::new(-q_one(), q_zero()); 2];
        let fit = minimize_affine_box(&covariance, &base, &columns, &inside, 4).unwrap();
        assert_eq!(fit, (vec![-q_one(), -q_one()], q_zero(), false));
        let outside = vec![Interval::new(q_zero(), q_one()); 2];
        let conflict = minimize_affine_box(&covariance, &base, &columns, &outside, 4).unwrap();
        assert_eq!(conflict, (vec![q_zero(), q_zero()], q_int(5), false));
    }

    #[test]
    fn affine_sweep_cap_is_distinct_from_branch_exhaustion() {
        let source = AFFINE.replace("value 6", "value 1");
        let tight = SearchBudget::default()
            .with_limit(SearchCap::Sweeps, 1)
            .unwrap();
        let finding = run_with_budget(&source, &tight);
        assert_exhaustion(&finding, "search", SearchCap::Sweeps, 1, 1);
        assert_eq!(run(&source).disposition.class_key(), "compared");
    }

    #[test]
    fn unbounded_offset_records_exhaustion_before_reporting_non_identifiability() {
        let source = SINGLE
            .replace(
                "theory model",
                "role anchor : Dimensionless\nmeasurement free_obs : anchor {\n value 0\n bounded free : abs(delta) <= inf along ones\n noise gaussian(sigma = 1)\n}\ntheory model",
            )
            .replace(
                "predict demo = theta",
                "predict demo = theta^2 + (1 - theta)^2\n  predict anchor = 0",
            )
            .replace("obs ~ model.demo", "obs, free_obs ~ model")
            .replace("at theta = 0", "at theta in [0,1]")
            .replace("value 3", "value 0")
            .replace("chi2 <= 1", "chi2 <= 1/32");
        let cap = SearchCap::BbNodes;
        let search = SearchBudget::default().with_limit(cap, 1).unwrap();
        let limited = run_with_budget(&source, &search);
        assert_eq!(limited.disposition.class_key(), "non_identifiable");
        assert_eq!(limited.measures["search.exhausted_cap"], cap.name());
        assert_eq!(limited.measures["search.exhausted_limit"], "1");
        assert_eq!(limited.measures["search.exhausted_progress"], "1");
        assert_core(&run(&source), "obs", 1);
    }

    #[test]
    fn a_capped_nominal_search_cannot_classify_a_feasible_systematic_shift() {
        let source = SINGLE
            .replace(
                "predict demo = theta",
                "predict demo = theta^2 + (1 - theta)^2",
            )
            .replace("at theta = 0", "at theta in [0,1]")
            .replace("value 3", "value 0")
            .replace("chi2 <= 1", "chi2 <= 1/32")
            .replace(
                "  noise",
                "  bounded offset : abs(delta) <= 1 along ones\n  noise",
            );
        let cap = SearchCap::BbNodes;
        let search = SearchBudget::default().with_limit(cap, 1).unwrap();
        let limited = run_with_budget(&source, &search);
        assert_exhaustion(&limited, "search", cap, 1, 1);
        assert_exhaustion(&limited, "search.no_sys", cap, 1, 1);
        assert!(matches!(
            limited.disposition,
            Disposition::Evaluated {
                outcome: Outcome::Unresolved {
                    reason: UnresolvedReason::WorkLimit,
                    detail,
                },
            } if detail.contains("nominal no-systematics check")
        ));
        assert_eq!(run(&source).disposition.class_key(), "systematics_limited");
    }

    #[test]
    fn dense_split_breaks_equal_width_ties_using_an_undecided_named_budget() {
        // Roots at 0, 1 and 3.9 keep both end slices inside the target band, so the
        // projection leaves the root box whole and its midpoint x = 2 fails.
        let src = dense_source()
            .replace(
                "predict square = x^2",
                "predict square = x * (x - 1) * (x - 3.9)",
            )
            .replace("target: square = 1 +- 1", "target: square = 0 +- 1")
            .replace("x in [0,4]", "x in [0,4]\n param z in [-0.1,0.1]")
            .replace("predict fixed = 0", "predict fixed = z")
            .replace(
                "accept chi2 <= 0.25",
                "at x in [0,4], z in [-0.1,0.1]\n accept target.chi2 <= 0.25",
            );
        let search = SearchBudget::default()
            .with_limit(SearchCap::ValidatedBoxes, 2)
            .unwrap();
        let pass = run_with_budget(&src, &search);
        assert_eq!(pass.disposition.class_key(), "compared", "{pass:?}");
        assert_eq!(pass.measures["witness.x"], "1");
        assert_eq!(pass.measures["witness.z"], "0");
    }

    #[test]
    fn screening_exhaustion_keeps_the_indivisible_straddle_diagnostic() {
        let source = format!(
            "{DENSE_ARTIFACTS}
            theory m {{ predict demo = 0 }}
            measurement dense : Vector[axis, Dimensionless] {{
                value 1
                noise gaussian(cov = cov)
            }}
            measurement a : demo = 0 +- 1
            measurement b : demo = 0 +- 1
            measurement c : demo = 0 +- 1
            compare agreement : dense, a, b, c ~ m
                accept dense.chi2 <= 5/3
                accept a.chi2 <= 1
                accept b.chi2 <= 1
                accept c.chi2 <= 1
                by consistency_graph"
        );
        let cap = SearchCap::ExactPairs;
        let search = SearchBudget::default().with_limit(cap, 1).unwrap();
        let finding = run_with_budget_and_store(&source, &search, &dense_store("0.2"));
        assert_exhaustion(&finding, "search.screening", cap, 1, 1);
        assert!(!finding.measures.contains_key("search.exhausted_cap"));
        assert!(matches!(
            finding.disposition,
            Disposition::Evaluated {
                outcome: Outcome::Unresolved {
                    reason: UnresolvedReason::BoundTooLoose,
                    detail,
                },
            } if detail == "validated enclosures straddle a block budget at an indivisible point"
        ));
    }

    #[test]
    fn validated_box_dimension_cap_counts_distinct_bounded_offsets() {
        let src = dense_source()
            .replace(
                "measurement target: square = 1 +- 1",
                "measurement target: square = 1 +- 1 {\n bounded a: abs(delta) <= 0.01 along 1\n bounded b: abs(delta) <= 0.01 along 1\n}",
            )
            .replace("accept chi2 <= 0.25", "witness x = 1\n accept chi2 <= 0.25");
        let cap = SearchCap::BoxDimensions;
        let search = SearchBudget::default().with_limit(cap, 1).unwrap();
        assert_exhaustion(&run_with_budget(&src, &search), "search", cap, 1, 2);
        let non_pd = run_with_budget(&src.replace("cov 0.5", "cov 2"), &search);
        assert!(
            matches!(
                non_pd.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::NonPositiveDefiniteCovariance,
                    ..
                }
            ),
            "{non_pd:?}"
        );
        assert!(!non_pd.measures.contains_key("search.exhausted_cap"));
        let pass = run_with_budget(&src, &search.with_limit(cap, 2).unwrap());
        assert_eq!(pass.disposition.class_key(), "compared", "{pass:?}");
        assert_eq!(pass.measures["search.budget.max_box_dimensions"], "2");
    }

    #[test]
    fn marco_limits_report_why_a_conflict_core_is_incomplete() {
        for cap in [
            SearchCap::MarcoSolves,
            SearchCap::MarcoBbNodes,
            SearchCap::MarcoUnexploredSteps,
            SearchCap::MarcoSeeds,
        ] {
            let search = SearchBudget::default().with_limit(cap, 1).unwrap();
            let finding = run_with_budget(AFFINE, &search);
            assert_eq!(finding.disposition.class_key(), "conflict", "{finding:?}");
            assert_eq!(finding.measures["conflict_cores.complete"], "false");
            assert_exhaustion(&finding, "conflict_core", cap, 1, 1);
        }
    }

    #[test]
    fn projected_core_enumeration_respects_the_configured_solve_cap() {
        let source = dense_source()
            .replace("predict square = x^2", "predict square = x")
            .replace("pad0: fixed = 0", "pad0: square = 4")
            .replace(
                "accept chi2 <= 0.25",
                "accept target.chi2 <= 1/4\n accept pad0.chi2 <= 1/4",
            );
        let cap = SearchCap::MarcoSolves;
        let search = SearchBudget::default().with_limit(cap, 1).unwrap();
        let limited = run_with_budget(&source, &search);
        assert_eq!(limited.disposition.class_key(), "conflict", "{limited:?}");
        assert_eq!(limited.measures["conflict_core"], "pad0,target");
        assert_eq!(limited.measures["conflict_core.minimal"], "unproved");
        assert_eq!(limited.measures["conflict_cores.complete"], "false");
        assert_exhaustion(&limited, "conflict_core", cap, 1, 1);

        let default = run(&source);
        assert_core(&default, "pad0,target", 2);
        assert_eq!(default.measures["conflict_cores.complete"], "true");
        assert!(!default.measures.contains_key("conflict_core.exhausted_cap"));
    }

    #[test]
    fn marco_seed_cap_stops_shrinking_before_storing_extra_omissions() {
        let projected = dense_source()
            .replace("predict square = x^2", "predict square = x")
            .replace("pad0: fixed = 0", "pad0: square = 4")
            .replace(
                "accept chi2 <= 0.25",
                "accept target.chi2 <= 1/4\n accept pad0.chi2 <= 1/4",
            );
        for (source, core, omissions) in [
            (AFFINE, "obs_sum,obs_x,obs_y", 3),
            (projected.as_str(), "pad0,target", 2),
        ] {
            let short_cap = omissions - 1;
            let under_cap = SearchBudget::default()
                .with_limit(SearchCap::MarcoSeeds, short_cap)
                .unwrap();
            let limited = run_with_budget(source, &under_cap);
            assert_eq!(limited.disposition.class_key(), "conflict", "{limited:?}");
            assert_eq!(limited.measures["conflict_core.minimal"], "unproved");
            assert_eq!(limited.measures["conflict_cores.complete"], "false");
            assert_exhaustion(
                &limited,
                "conflict_core",
                SearchCap::MarcoSeeds,
                short_cap,
                short_cap,
            );

            let exact_cap = SearchBudget::default()
                .with_limit(SearchCap::MarcoSeeds, omissions)
                .unwrap();
            let proved = run_with_budget(source, &exact_cap);
            assert_core(&proved, core, omissions);
            assert_eq!(proved.measures["conflict_cores.complete"], "true");
            assert!(!proved.measures.contains_key("conflict_core.exhausted_cap"));
        }
    }

    #[test]
    fn marco_subset_exhaustion_keeps_a_proved_conflict_core() {
        let source = SINGLE
            .replace(
                "theory model",
                "role constant: Dimensionless\nmeasurement zz_bad: constant = 0 +- 1\ntheory model",
            )
            .replace(
                "predict demo = theta",
                "predict demo = theta^2\n  predict constant = 10",
            )
            .replace("obs ~ model.demo", "obs, zz_bad ~ model")
            .replace("at theta = 0", "at theta in [0,4]")
            .replace("value 3", "value 1")
            .replace("chi2 <= 1", "chi2 <= 0.25");
        let cap = SearchCap::MarcoSubsetNodes;
        let search = SearchBudget::default().with_limit(cap, 1).unwrap();
        let conflict = run_with_budget(&source, &search);
        assert_core(&conflict, "zz_bad", 1);
        assert_eq!(conflict.measures["conflict_cores.complete"], "false");
        assert_exhaustion(&conflict, "conflict_core", cap, 1, 1);
    }

    #[test]
    fn invalid_caps_and_input_refusals_are_distinct_from_search_exhaustion() {
        for cap in SearchCap::ALL {
            let search = SearchBudget::default();
            assert_eq!(
                search.clone().with_limit(cap, 0),
                Err(InvalidSearchBudget(cap))
            );
            let mut invalid = search;
            invalid.limits[cap as usize] = 0;
            assert_eq!(invalid.validate(), Err(InvalidSearchBudget(cap)));
        }
        let search = SearchBudget::default()
            .with_limit(SearchCap::ValidatedBoxes, 1)
            .unwrap()
            .with_limit(SearchCap::BbNodes, 1)
            .unwrap();
        let non_pd = run_with_budget(&dense_source().replace("cov 0.5", "cov 2"), &search);
        let bad_domain = SINGLE
            .replace(
                "  noise",
                "  bounded free : abs(delta) <= inf along ones\n  noise",
            )
            .replace("predict demo = theta", "predict demo = 1 / theta");
        let undefined = run_with_budget(&bad_domain, &search);
        for (finding, expected) in [
            (non_pd, RefusalReason::NonPositiveDefiniteCovariance),
            (undefined, RefusalReason::DomainViolation),
        ] {
            assert!(
                matches!(
                    finding.disposition,
                    Disposition::Blocked { reason, .. } if reason == expected
                ),
                "{finding:?}"
            );
            assert_eq!(finding.measures["search.budget.max_validated_boxes"], "1");
            assert_eq!(finding.measures["search.budget.max_bb_nodes"], "1");
            assert!(!finding.measures.contains_key("search.exhausted_cap"));
        }
    }

    #[test]
    fn unbounded_systematic_with_an_uncertified_prediction_domain_is_unresolved() {
        let source = r#"
role demo : Dimensionless
measurement obs : demo = 0 +- 1 {
  bounded offset : abs(delta) <= inf along ones
}
theory model {
  param t in [-1, 1]
  where t + t >= 1
  predict demo = 1 / t
}
compare agreement : obs ~ model witness t = 1/2 accept chi2 <= 1 by consistency_graph
"#;
        let search = SearchBudget::default()
            .with_limit(SearchCap::BbNodes, 1)
            .unwrap();
        let finding = run_with_budget(source, &search);
        assert!(
            matches!(
                &finding.disposition,
                Disposition::Evaluated {
                    outcome: Outcome::Unresolved {
                        reason: UnresolvedReason::WorkLimit,
                        detail,
                    },
                } if detail.contains("cannot certify prediction definedness")
                    && detail.contains("max_bb_nodes")
            ),
            "{finding:?}"
        );
    }

    #[test]
    fn restricted_domain_nonemptiness_budget_is_work_limit() {
        let source = r#"
role demo : Dimensionless
measurement obs : demo = 10 +- 1
theory model {
  param t in [-1, 1]
  where (t - 0.123456) * (t - 0.123456) <= 0.0001
  predict demo = 0
}
compare agreement : obs ~ model accept chi2 <= 1 by consistency_graph
"#;
        let tight = SearchBudget::default()
            .with_limit(SearchCap::BbNodes, 1)
            .unwrap();
        let limited = run_with_budget(source, &tight);
        assert!(
            matches!(
                &limited.disposition,
                Disposition::Evaluated {
                    outcome: Outcome::Unresolved {
                        reason: UnresolvedReason::WorkLimit,
                        detail,
                    },
                } if detail.contains("where") && detail.contains("max_bb_nodes")
            ),
            "{limited:?}"
        );
        assert_core(&run(source), "obs", 1);
        let pass = run(&source
            .replace("demo = 10 +- 1", "demo = 0 +- 1")
            .replace("accept chi2", "witness t = 0.123456 accept chi2"));
        assert_eq!(pass.disposition.class_key(), "compared", "{pass:?}");
        let empty = run(&source.replace(
            "(t - 0.123456) * (t - 0.123456) <= 0.0001",
            "t * t + 1 <= 0",
        ));
        assert!(
            matches!(
                empty.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::DomainViolation,
                    ..
                }
            ),
            "{empty:?}"
        );
    }

    fn number(finding: &Finding, key: &str) -> Q {
        finding.measures[key].as_rational().unwrap()
    }

    fn assert_core(finding: &Finding, names: &str, size: usize) {
        assert!(
            matches!(
                finding.disposition,
                Disposition::Evaluated {
                    outcome: Outcome::Conflict {
                        kind: ConflictKind::CertifiedEnclosure,
                        method: EvidenceMethod::StatisticalComparison,
                        ..
                    },
                }
            ),
            "{:?}",
            finding.disposition
        );
        assert_eq!(finding.measures["conflict_core"], names);
        assert_eq!(finding.measures["conflict_core.size"], size.to_string());
        assert_eq!(finding.measures["conflict_core.minimal"], "proved");
    }

    #[test]
    fn conditioning_refusals_preserve_the_resolved_cross_field_chain() {
        let source = SINGLE
            .replace(
                "role demo",
                "assumption regime.cal : regime\nrole local.x : Dimensionless\nrole demo",
            )
            .replace("measurement obs", "inference obs")
            .replace(
                "  value 3",
                "  value 3\n  conditioned on fid requires regime.cal",
            )
            .replace("predict demo", "predict local.x")
            .replace(
                "compare agreement : obs ~ model.demo",
                "rule relay : (local.x) -> demo\n  = x\ncompare agreement : obs ~ model",
            );
        for method in ["gaussian_ldlt", "consistency_graph"] {
            let blocked = run(&source.replace("consistency_graph", method));
            assert!(matches!(blocked.disposition, Disposition::Blocked {
                reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(ref missing), ..
            } if missing == "regime.cal"));
            assert_eq!(blocked.bridge_id.as_deref(), Some("relay(model.local.x)"));
        }
    }

    #[test]
    fn a_reduction_cannot_grant_its_own_or_an_upstream_requirement() {
        let source = r#"
assumption regime.local : regime
assumption regime.other : regime
role x : Dimensionless
role y : Dimensionless
role z : Dimensionless
theory model {
  param theta : Dimensionless
  predict x = theta
}
rule first : (x) -> y
  requires regime.local, regime.other
  grants regime.local
  = x
rule last : (y) -> z
  grants regime.local
  = y
measurement obs : z {
  value 0
  noise gaussian(sigma = 1)
}
compare agreement : obs ~ model
  at theta = 0
  accept chi2 <= 1
  assuming regime.other
  by gaussian_ldlt
"#;
        let finding = run(source);
        assert_eq!(finding.bridge_id.as_deref(), Some("last(first(model.x))"));
        assert!(matches!(finding.disposition, Disposition::Blocked {
            reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(ref missing), ..
        } if missing == "regime.local"));
        for granted in [
            source.replace(
                "assuming regime.other",
                "assuming regime.other, regime.local",
            ),
            source.replace(
                "predict x = theta",
                "predict x = theta assuming regime.local",
            ),
            source
                .replace("  requires regime.local, regime.other\n", "")
                .replace(
                    "rule last : (y) -> z",
                    "rule last : (y) -> z\n  requires regime.local",
                ),
        ] {
            assert_eq!(run(&granted).disposition.class_key(), "compared");
        }
        let unknown = source.replace("requires regime.local", "requires regime.unknown");
        let report = check(
            &[SourceFile::new("unknown", unknown)],
            &MemoryStore::default(),
        );
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.code == plumb::syntax::diag::Code::UnresolvedName)
        );
    }

    #[test]
    fn interval_coefficient_tightens_both_parameter_bounds() {
        let source = SINGLE
            .replace("theta", "zeta")
            .replace("  predict demo = zeta", "  predict demo = pi * zeta")
            .replace("at zeta = 0", "at zeta in [-1e-5, 1e-5]")
            .replace("value 3", "value 1e-8")
            .replace("sigma = 1", "sigma = 4e-8");
        let finding = run(&source);
        assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
        let Interval { lo, hi } = bounds(&finding, "param.zeta");
        let pi = Interval::pi();
        let scale = plumb::evaluate::num::q_from_str("1e-8").unwrap();
        assert!(lo <= -q_int(3) * &scale / &pi.lo && hi >= q_int(5) * &scale / &pi.lo);
        assert!(lo > -&scale && hi < q_int(2) * scale);
    }

    #[test]
    fn varying_alpha_log_coefficient_retains_the_asymmetric_feasible_band() {
        use plumb::evaluate::num::q_from_str;
        let source = SINGLE
            .replace("theta", "zeta")
            .replace("  predict demo = zeta", "  predict demo = ln(2.15) * zeta")
            .replace("at zeta = 0", "at zeta in [-1e-5, 1e-5]")
            .replace("value 3", "value -2.3e-9")
            .replace("sigma = 1", "sigma = 1e-8");
        let finding = run(&source);
        assert_eq!(finding.disposition.class_key(), "compared");
        let Interval { lo, hi } = bounds(&finding, "param.zeta");
        assert!(q_from_str("-1.61e-8").unwrap() < lo && lo <= q_from_str("-1.606e-8").unwrap());
        assert!(q_from_str("1.005e-8").unwrap() <= hi && hi < q_from_str("1.01e-8").unwrap());
    }

    #[test]
    fn nonlinear_proposals_must_pass_the_original_score_and_domain() {
        let source = SINGLE
            .replace("predict demo = theta", "predict demo = theta^2")
            .replace("at theta = 0", "at theta in [1, 2]\n  witness theta = 1")
            .replace("sigma = 1", "sigma = 0.001");
        let fit = run(&source);
        assert_eq!(fit.disposition.class_key(), "compared");
        let x = number(&fit, "witness.theta");
        assert!((&x * &x - q_int(3)).abs() <= q_rat(1, 1000));
        assert_eq!(
            run(&source.replace("value 3", "value 5"))
                .disposition
                .class_key(),
            "conflict"
        );
        assert_eq!(
            run(&source.replace("witness theta = 1", "witness theta = 3"))
                .disposition
                .class_key(),
            "blocked"
        );
    }

    #[test]
    fn nonlinear_hull_encloses_all_extrema_of_a_two_parameter_shell() {
        let source = SINGLE
            .replace(
                "theta : Dimensionless",
                "y : Dimensionless\n  param theta : Dimensionless",
            )
            .replace("  predict demo = theta", "  predict demo = theta^2 + y^2")
            .replace("value 3", "value 1")
            .replace(
                "at theta = 0",
                "at theta in [-10, 10], y in [-10, 10]\n  witness theta = 1, y = 0",
            )
            .replace("sigma = 1", "sigma = 0.01");
        let finding = run(&source);
        assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
        for name in ["theta", "y"] {
            let Interval { lo, hi } = bounds(&finding, &format!("param.{name}"));
            assert!(lo <= -q_one() && hi >= q_one());
            assert!(lo > -q_rat(11, 10) && hi < q_rat(11, 10));
        }
    }

    #[test]
    fn fixed_and_fitted_quantities_use_declared_units() {
        for unit in ["deg", "mag"] {
            let source = SINGLE
                .replace("Dimensionless", unit)
                .replace("value 3", &format!("value 1 {unit}"))
                .replace("sigma = 1", &format!("sigma = 1 {unit}"));
            let fixed = run(&source.replace("theta = 0", &format!("theta = 1 {unit}")));
            assert_eq!(fixed.measures["at.theta.fixed"], "1");
            assert_eq!(fixed.measures["at.theta.unit"], unit);
            let fit = run(&source.replace("theta = 0", &format!("theta in [0 {unit}, 2 {unit}]")));
            assert_eq!(fit.measures["witness.theta"], "1");
            assert_eq!(fit.measures["witness.theta.unit"], unit);
            assert_eq!(fit.measures["param.theta.unit"], unit);
        }
    }

    #[test]
    fn affine_witness_checks_fixed_and_box_bindings() {
        let finding = run(&AFFINE.replace("value 6", "value 1"));
        assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
        assert!(!finding.assumptions.contains("agreement::fixed.scale"));
        let x = number(&finding, "witness.x");
        let y = number(&finding, "witness.y");
        assert_eq!(number(&finding, "witness.scale"), q_one());
        let r = q_one() - &x - &y;
        let chi2 = &x * &x + &y * &y + &r * &r;
        assert!(chi2 <= q_one());
        assert_eq!(number(&finding, "chi2"), chi2);
    }

    #[test]
    fn affine_indirect_conflict_core_is_canonical_and_carries_assumptions() {
        for (src, expected) in [
            (AFFINE.to_owned(), "obs_sum,obs_x,obs_y"),
            (
                AFFINE
                    .replace("obs_x", "zeta")
                    .replace("obs_y", "alpha")
                    .replace("obs_sum", "mu")
                    .replace("obs_anchor", "beta"),
                "alpha,mu,zeta",
            ),
        ] {
            let finding = run(&src);
            assert_core(&finding, expected, 3);
            assert!(finding.assumptions.contains("agreement::fixed.scale"));
            for lower in [
                bounds(&finding, "chi2_min").lo,
                number(&finding, "core.chi2_min.lo"),
            ] {
                assert!(q_one() < lower && lower <= q_int(12));
            }
            assert_eq!(
                finding.measures["conflict_core.assumptions"],
                "a.sum,a.x,a.y,agreement::box.x,agreement::box.y,agreement::fixed.scale,stat.judgment,t.linearity"
            );
        }
    }

    #[test]
    fn disjoint_observable_cores_are_both_certified() {
        let source = AFFINE
            .replace("predict sum_role = linear_sum", "predict sum_role = x")
            .replace("predict anchor = 0", "predict anchor = y")
            .replace(
                "value 0\n  noise gaussian(sigma = 1) assuming a.unrelated",
                "value 6\n  noise gaussian(sigma = 1) assuming a.unrelated",
            )
            .replace("obs_x", "a1")
            .replace("obs_sum", "a2")
            .replace("obs_y", "b1")
            .replace("obs_anchor", "b2");
        let finding = run(&source);
        assert_core(&finding, "a1,a2", 2);
        assert_eq!(finding.measures["conflict_cores"], "a1,a2; b1,b2");
        assert_eq!(finding.measures["conflict_cores.complete"], "true");
        let pass = run(&source.replace("value 6", "value 0"));
        assert_eq!(pass.disposition.class_key(), "compared");
        assert!(!pass.measures.contains_key("conflict_cores"));
    }

    #[test]
    fn core_cap_reports_incomplete_only_when_another_core_exists() {
        let cap = SearchCap::ConflictCores;
        let limit = SearchBudget::default().limit(cap);
        for count in [limit, limit + 1] {
            let names: Vec<_> = (0..count).map(|i| format!("a{i:02}")).collect();
            let rows = names
                .iter()
                .map(|name| format!("measurement {name}: demo = 3 +- 1 {{}}"))
                .collect::<Vec<_>>()
                .join("\n");
            let finding = run(&format!(
                "role demo: Dimensionless\n{rows}\ntheory t {{\n predict demo = 0\n}}\ncompare agreement: {} ~ t\n accept chi2 <= 1\n by consistency_graph",
                names.join(", ")
            ));
            assert_eq!(
                finding.measures["conflict_cores"],
                names[..limit].join("; ")
            );
            assert_eq!(
                finding.measures["conflict_cores.complete"],
                (count == limit).to_string()
            );
            if count > limit {
                assert_exhaustion(&finding, "conflict_core", cap, limit, limit);
            } else {
                assert!(!finding.measures.contains_key("conflict_core.exhausted_cap"));
            }
        }
    }

    #[test]
    fn five_nonlinear_rows_refine_past_the_first_witness() {
        let rows = (0..5)
            .map(|i| format!("measurement a{i} : demo = 1 +- 1 {{}}"))
            .collect::<Vec<_>>()
            .join("\n");
        let finding = run(&format!(
            "role demo : Dimensionless\n{rows}\ntheory proposal {{\n param x in [0, 4]\n predict demo = x^2\n}}\ncompare agreement: a0,a1,a2,a3,a4 ~ proposal\n accept chi2 <= 100\n by consistency_graph"
        ));
        assert_eq!(finding.disposition.class_key(), "compared");
        assert_eq!(bounds(&finding, "chi2_min").hi, q_zero());
    }

    #[test]
    fn affine_solver_profiles_fifteen_bounded_directions() {
        let stages = (0..15)
            .map(|i| format!("  bounded b{i} : abs(delta) <= 1 along ones\n"))
            .collect::<String>();
        let src = SINGLE
            .replace("  noise", &format!("{stages}  noise"))
            .replace("chi2 <= 1", "chi2 <= 0");
        let fits = run(&src.replace("value 3", "value 15"));
        let Disposition::Evaluated {
            outcome: Outcome::SystematicsLimited { limited_by, .. },
        } = &fits.disposition
        else {
            panic!("{fits:?}")
        };
        assert_eq!(limited_by.len(), 15);
        assert_eq!(number(&fits, "chi2_no_sys.lo"), q_int(225));
        assert_eq!(number(&fits, "chi2_with_sys.hi"), q_zero());

        let conflicts = run(&src.replace("value 3", "value 16"));
        assert_core(&conflicts, "obs", 1);
        assert_eq!(bounds(&conflicts, "chi2_min").lo, q_one());
    }

    #[test]
    fn nonlinear_indirect_conflict_prunes_boxes_and_removes_anchor() {
        let finding = run(NONLINEAR);
        assert_core(&finding, "obs_h,obs_product,obs_rd", 3);
        assert!(number(&finding, "core.chi2_min.lo") > q_one());
    }

    #[test]
    fn bounded_reconciliation_respects_inclusive_and_strict_budgets() {
        let src = SINGLE.replace(
            "  noise",
            "  bounded local : abs(delta) <= 2 along ones\n  noise",
        );
        let fits = run(&src);
        assert_eq!(
            fits.disposition.class_key(),
            "systematics_limited",
            "{fits:?}"
        );
        assert_eq!(number(&fits, "chi2_no_sys.lo"), q_int(9));
        assert_eq!(number(&fits, "chi2_with_sys.hi"), q_one());
        assert_eq!(number(&fits, "witness.systematic.obs.local"), q_int(2));
        let conflicts = run(&src.replace("chi2 <= 1", "chi2 < 1"));
        assert_core(&conflicts, "obs", 1);
        assert_eq!(bounds(&conflicts, "chi2_min").lo, q_one());

        let strict = run(&src.replace("delta) <= 2", "delta) < 2"));
        assert!(matches!(
            strict.disposition,
            Disposition::Evaluated {
                outcome: Outcome::Unresolved {
                    reason: UnresolvedReason::OptimizerInconclusive,
                    ..
                },
            }
        ));
    }

    #[test]
    fn tight_overlap_is_inconclusive() {
        let src = AFFINE
            .replace("  value 6", "  value 1")
            .replace("predict x = x", "predict x = x - y/2")
            .replace("obs_x, obs_y, obs_sum, obs_anchor ~", "obs_x, obs_sum ~")
            .replace("x in [-2, 6], y in [-2, 6]", "x in [0, 2], y in [-2, 2]")
            .replace("chi2 <= 1", "chi2 <= 0");
        let finding = run(&src);
        assert!(
            matches!(
                finding.disposition,
                Disposition::Evaluated {
                    outcome: Outcome::Unresolved {
                        reason: UnresolvedReason::WorkLimit,
                        ..
                    },
                }
            ),
            "{finding:?}"
        );
        assert!(!finding.measures.contains_key("conflict_core"));
    }

    #[test]
    fn fixed_budget_refuses_p_values_missing_budgets_and_reverse_boxes() {
        for src in [
            SINGLE.replace("chi2 <= 1", "p_value >= 0.05"),
            SINGLE.replace("  accept chi2 <= 1\n", ""),
            SINGLE.replace("chi2 <= 1", "chi2 <= -1"),
            SINGLE.replace("theta = 0", "theta in [1, 0]"),
        ] {
            let finding = run(&src);
            assert!(
                matches!(
                    finding.disposition,
                    Disposition::Blocked {
                        reason: RefusalReason::IncompatibleConditioning,
                        blocked_by: None,
                        ..
                    }
                ),
                "{finding:?}"
            );
        }
    }

    const ALIASES: &str = r#"
import shared_bias (offset as offset_b, offset as offset_a)

role first_role : Dimensionless
measurement first : first_role as Dimensionless {
  value 1
  shared offset_a along ones
  noise gaussian(sigma = 1)
}
role second_role : Dimensionless
measurement second : second_role as Dimensionless {
  value -1
  shared offset_b along ones
  noise gaussian(sigma = 1)
}
theory model {
  param x : Dimensionless
  predict first_role = x
  predict second_role = x
}
compare agreement : first, second ~ model
  at x = 0
  accept chi2 <= 3/5
  by consistency_graph
"#;

    fn aliases(src: &str, shared: &str) -> Finding {
        let library = BTreeMap::from([(
            "shared_bias".into(),
            SourceFile::new("shared_bias.plumb", shared),
        )]);
        checked_finding(check_with_modules(
            &[SourceFile::new("network.plumb", src)],
            &library,
            &MemoryStore::default(),
        ))
    }

    #[test]
    fn shared_gaussian_aliases_pool_and_mus_marginalizes_covariance() {
        let source = "nuisance offset : Dimensionless ~ gaussian(sigma = 1)\n";
        let finding = aliases(ALIASES, source);
        // V = [[2, 1], [1, 2]]: the marginal singleton chi2 is 1/2, and its precision slice gives 2/3.
        assert_core(&finding, "first,second", 2);
        assert_eq!(bounds(&finding, "chi2_min").lo, q_int(2));
        for name in ["first", "second"] {
            let single = aliases(
                &ALIASES.replace("first, second ~", &format!("{name} ~")),
                source,
            );
            assert_eq!(single.disposition.class_key(), "compared", "{single:?}");
            assert_eq!(number(&single, "chi2"), q_rat(1, 2));
        }
    }

    #[test]
    fn conjunctive_budgets_use_one_shared_shift_and_charge_each_gaussian_prior_once() {
        let budgets = ALIASES.replace(
            "chi2 <= 3/5",
            "first.chi2 <= 3/5, second.chi2 <= 3/5, chi2 <= 3",
        );
        for source in [
            "nuisance offset : Dimensionless ~ gaussian(sigma = 1)",
            "bounded offset : abs(delta) <= 1",
        ] {
            let conflict = aliases(&budgets, source);
            assert_core(&conflict, "first,second", 2);
            let pass = aliases(&budgets.replace("value -1", "value 1"), source);
            if source.starts_with("bounded") {
                assert_eq!(pass.disposition.class_key(), "systematics_limited");
            } else {
                assert_eq!(pass.disposition.class_key(), "compared");
                let pull = pass
                    .measures
                    .iter()
                    .find(|(k, _)| k.starts_with("witness.gaussian."))
                    .unwrap()
                    .1;
                let z = pull.as_rational().unwrap();
                let residual2 = (q_one() - &z).pow(2);
                let prior = z.pow(2);
                assert_eq!(number(&pass, "first.chi2.hi"), &residual2 + &prior);
                assert_eq!(number(&pass, "second.chi2.hi"), &residual2 + &prior);
                assert_eq!(number(&pass, "chi2"), q_int(2) * residual2 + prior);
            }
        }
    }

    #[test]
    fn supplied_witness_is_checked_first_and_never_substitutes_for_a_global_certificate() {
        let src = SINGLE
            .replace("theta = 0", "theta in [0, 8]\n  witness theta = 2")
            .replace(
                "accept chi2 <= 1",
                "accept obs.chi2 <= 1\n  accept chi2 <= 2",
            );
        let pass = run(&src);
        assert_eq!(number(&pass, "witness.theta"), q_int(2));
        assert_eq!(number(&pass, "chi2"), q_one());
        assert_eq!(bounds(&pass, "chi2_min").lo, q_zero());
        assert_eq!(bounds(&pass, "chi2_min").hi, q_zero());
        let fallback = run(&src.replace("obs.chi2 <= 1", "obs.chi2 < 1"));
        assert_eq!(number(&fallback, "witness.theta"), q_int(3));
        let conflict = run(&src.replace("value 3", "value 10"));
        assert_core(&conflict, "obs", 1);
        for bad in ["theta = -1", "theta = 9", "other = 2"] {
            let f = run(&src.replace("witness theta = 2", &format!("witness {bad}")));
            assert!(
                matches!(
                    f.disposition,
                    Disposition::Blocked {
                        reason: RefusalReason::DomainViolation,
                        ..
                    }
                ),
                "{f:?}"
            );
        }
        let unknown = src.replace("obs.chi2", "another.chi2");
        let report = check(
            &[SourceFile::new("unknown.plumb", unknown)],
            &MemoryStore::default(),
        );
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.message.contains("another.chi2"))
        );
    }

    #[test]
    fn an_affine_fit_retains_the_exact_endpoints_allowed_by_a_shared_offset() {
        let input = r#"
role signal
measurement datum: signal = 20 +- 1
theory model {
  param a in [0,40]
  param z in [-1,1]
  predict signal = a + z
}
compare agreement: datum ~ model accept chi2 <= 1 by consistency_graph
"#;
        for (formula, lo, hi) in [
            ("a + z", 18, 22),
            ("a - 3 * z", 16, 24),
            ("40 - a + z", 18, 22),
            ("2 * a + z", 9, 11),
        ] {
            let finding = run(&input.replace("a + z", formula));
            assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
            assert_eq!(
                bounds(&finding, "param.a"),
                Interval::new(q_int(lo), q_int(hi)),
                "{formula}"
            );
            assert_eq!(
                bounds(&finding, "param.z"),
                Interval::new(q_int(-1), q_int(1))
            );
        }
        let shifted = input.replace(
            "20 +- 1",
            "20 +- 1 { bounded offset: abs(delta) <= 3 along -1 }",
        );
        let fit = run(&shifted);
        assert_eq!(bounds(&fit, "param.a"), Interval::new(q_int(15), q_int(25)));
        let incompatible = run(&shifted.replace("[0,40]", "[0,14]"));
        assert_eq!(incompatible.disposition.class_key(), "conflict");
    }

    #[test]
    fn affine_parameter_support_uses_the_joint_covariance_and_refuses_an_invalid_one() {
        let input = r#"
role signal
measurement first: signal = 20 +- 1
measurement second: signal = 20 +- 1
correlated pair: first, second cov 0.28
theory model {
  param a in [0,40]
  param z in [-1,1]
  predict signal = a + z
}
compare agreement: first, second ~ model accept chi2 <= 1 by consistency_graph
"#;
        // The variance of the mean is (1 + rho)/2. Both endpoints require an extreme z.
        for (rho, radius) in [("0.28", q_rat(4, 5)), ("-0.28", q_rat(3, 5))] {
            let source = input.replace("0.28", rho);
            let fit = run(&source);
            assert_eq!(fit.disposition.class_key(), "compared", "{fit:?}");
            let interval = bounds(&fit, "param.a");
            assert_eq!(
                interval,
                Interval::new(q_int(19) - &radius, q_int(21) + &radius)
            );
            for (endpoint, shift) in [(&interval.lo, 1), (&interval.hi, -1)] {
                let fixed = source.replace(
                    "first, second ~ model",
                    &format!("first, second ~ model at a = {endpoint}, z = {shift}"),
                );
                assert_eq!(run(&fixed).disposition.class_key(), "compared");
                assert_eq!(
                    run(&fixed.replace("chi2 <=", "chi2 <"))
                        .disposition
                        .class_key(),
                    "conflict"
                );
            }
        }
        let invalid = run(&input.replace("0.28", "1.1"));
        assert!(matches!(
            invalid.disposition,
            Disposition::Blocked {
                reason: RefusalReason::NonPositiveDefiniteCovariance,
                ..
            }
        ));
        assert!(!invalid.measures.contains_key("param.a"));
    }

    #[test]
    fn boxes_shrink_with_information_and_new_free_directions_are_ledger_premises() {
        let base = AFFINE
            .replace("obs_x, obs_y, obs_sum, obs_anchor ~", "obs_x ~")
            .replace("y in [-2, 6]", "y = 0")
            .replace("x in [-2, 6]", "x in [-8, 8]")
            .replace("chi2 <= 1", "chi2 <= 4");
        let loose = run(&base);
        let tight = run(&base
            .replace("obs_x ~", "obs_x, obs_anchor ~")
            .replace("predict anchor = 0", "predict anchor = x")
            .replace(
                "sigma = 1) assuming a.unrelated",
                "sigma = 1/4) assuming a.unrelated",
            ));
        assert!(
            bounds(&loose, "param.x").lo <= q_int(-2) && bounds(&loose, "param.x").hi >= q_int(2)
        );
        assert!(bounds(&tight, "param.x").lo > bounds(&loose, "param.x").lo);
        assert!(bounds(&tight, "param.x").hi < bounds(&loose, "param.x").hi);
        // +/- 2/sqrt(17) remain possible. No fixed amount of subdivision can discard either.
        assert!(bounds(&tight, "param.x").lo.pow(2) * q_int(17) >= q_int(4));
        assert!(bounds(&tight, "param.x").hi.pow(2) * q_int(17) >= q_int(4));
        let extra = run(&base
            .replace(
                "scale : Dimensionless",
                "fudge : Dimensionless\n  param scale : Dimensionless",
            )
            .replace("scale = 1", "scale = 1, fudge in [-99, 99]"));
        assert!(!loose.assumptions.contains("agreement::box.fudge"));
        assert_eq!(
            extra.assumptions.assumptions["agreement::box.fudge"].statement,
            "fudge in [-99, 99]"
        );
        assert_eq!(bounds(&extra, "param.fudge").lo, q_int(-99));
        assert_eq!(bounds(&extra, "at.fudge").hi, q_int(99));
        assert_eq!(number(&extra, "at.scale.fixed"), q_one());
        assert_eq!(extra.measures["param.fudge.unit"], "Dimensionless");
    }

    #[test]
    fn unselected_piecewise_arm_does_not_force_a_let_binding() {
        let fit = run(&SINGLE.replace(
            "  predict demo = theta",
            "  predict demo = let y = 1 / theta in if theta == 0 then 3 else y",
        ));
        assert_eq!(fit.disposition.class_key(), "compared", "{fit:?}");
    }

    #[test]
    fn derivative_model_retains_the_shared_parameter() {
        let src = SINGLE
            .replace(
                "  predict demo = theta",
                "  predict demo = deriv(theta, theta^2)",
            )
            .replace("theta = 0", "theta in [0, 3]\n  witness theta = 1.5")
            .replace("chi2 <= 1", "chi2 <= 0");
        let area = src.replace("theta^2", "integral(z in range(0, theta), 2 * z)");
        let integrated = run(&area);
        assert_eq!(
            integrated.disposition.class_key(),
            "compared",
            "{integrated:?}"
        );
        assert_eq!(number(&integrated, "witness.theta"), q_rat(3, 2));
        let fit = run(&src);
        assert_eq!(fit.disposition.class_key(), "compared", "{fit:?}");
        assert_eq!(number(&fit, "witness.theta"), q_rat(3, 2));
        assert_eq!(
            run(&src.replace("theta in [0, 3]\n  witness theta = 1.5", "theta = 1"))
                .disposition
                .class_key(),
            "conflict"
        );
    }

    #[test]
    fn piecewise_model_shares_a_parameter_between_blocks() {
        let src = AFFINE
            .replace("obs_x, obs_y, obs_sum, obs_anchor ~", "obs_x, obs_anchor ~")
            .replace(
                "predict anchor = 0",
                "predict anchor = if x < 0 then -x else x",
            )
            .replace(
                "value 0\n  noise gaussian(sigma = 1) assuming a.unrelated",
                "value 4\n  noise gaussian(sigma = 1) assuming a.unrelated",
            )
            .replace(
                "y in [-2, 6], scale = 1",
                "y = 0, scale = 1\n  witness x = 1",
            )
            .replace("chi2 <= 1", "obs_x.chi2 <= 2.25, obs_anchor.chi2 <= 9");
        let fit = run(&src);
        assert_eq!(fit.disposition.class_key(), "compared", "{fit:?}");
        assert_eq!(number(&fit, "witness.x"), q_one());
    }

    #[test]
    fn block_only_budgets_search_for_a_common_parameter_and_certify_disjoint_regions() {
        let src = AFFINE
            .replace("obs_x, obs_y, obs_sum, obs_anchor ~", "obs_x, obs_anchor ~")
            .replace("predict anchor = 0", "predict anchor = x")
            .replace(
                "value 0\n  noise gaussian(sigma = 1) assuming a.unrelated",
                "value 4\n  noise gaussian(sigma = 1) assuming a.unrelated",
            )
            .replace("y in [-2, 6]", "y = 0")
            .replace("chi2 <= 1", "obs_x.chi2 <= 2.25, obs_anchor.chi2 <= 9");
        let found = run(&src);
        let x = number(&found, "witness.x");
        assert!(q_one() <= x && x <= q_rat(3, 2));
        assert_core(
            &run(&src.replace("obs_anchor.chi2 <= 9", "obs_anchor.chi2 <= 4")),
            "obs_anchor,obs_x",
            2,
        );
    }

    #[test]
    fn supplied_parameter_can_pass_with_a_shift_before_blind_parameter_search() {
        let src = SINGLE
            .replace("theta = 0", "theta in [0, 8]\n  witness theta = 2")
            .replace(
                "  noise",
                "  bounded local : abs(delta) <= 1 along ones\n  noise",
            )
            .replace("chi2 <= 1", "obs.chi2 <= 0");
        let fit = run(&src);
        assert_eq!(fit.disposition.class_key(), "compared", "{fit:?}");
        assert_eq!(number(&fit, "witness.theta"), q_int(2));
        assert_eq!(number(&fit, "witness.systematic.obs.local"), q_one());
        let required = run(&src.replace("theta in [0, 8]", "theta in [0, 2]"));
        assert_eq!(required.disposition.class_key(), "systematics_limited");
    }

    #[test]
    fn objective_bounds_include_points_excluded_by_a_block_budget() {
        let src = AFFINE
            .replace("obs_x, obs_y, obs_sum, obs_anchor ~", "obs_x, obs_anchor ~")
            .replace("predict anchor = 0", "predict anchor = x")
            .replace(
                "value 0\n  noise gaussian(sigma = 1) assuming a.unrelated",
                "value 4\n  noise gaussian(sigma = 1) assuming a.unrelated",
            )
            .replace("y in [-2, 6]", "y = 0")
            .replace(
                "accept chi2 <= 1",
                "witness x = 1\n  accept obs_x.chi2 <= 1, chi2 <= 11",
            );
        let pass = run(&src);
        assert_eq!(number(&pass, "chi2"), q_int(10));
        assert_eq!(bounds(&pass, "chi2_min"), Interval::from_int(8));
        assert!(bounds(&pass, "param.x").hi < q_int(2));
    }

    #[test]
    fn backward_hull_keeps_disconnected_witnesses_and_admissible_systematics() {
        let islands = run(&SINGLE
            .replace("theta = 0", "theta in [-3, 3]\n  witness theta = 2")
            .replace("predict demo = theta", "predict demo = theta^2")
            .replace("value 3", "value 4")
            .replace("chi2 <= 1", "chi2 <= 0"));
        assert!(bounds(&islands, "param.theta").lo <= q_int(-2));
        assert!(bounds(&islands, "param.theta").hi >= q_int(2));
        let full = run(&SINGLE
            .replace("theta = 0", "theta in [-8, 8]")
            .replace("value 3", "value 0")
            .replace(
                "  noise",
                "  bounded offset : abs(delta) <= 3 along ones\n  noise",
            ));
        assert!(bounds(&full, "param.theta").lo <= q_int(-4));
        assert!(bounds(&full, "param.theta").hi >= q_int(4));
    }

    #[test]
    fn shared_bounded_aliases_keep_the_same_coordinate() {
        let finding = aliases(ALIASES, "bounded offset : abs(delta) <= 1\n");
        assert_core(&finding, "first,second", 2);
        assert_eq!(bounds(&finding, "chi2_min").lo, q_int(2));
    }

    #[test]
    fn affine_transforms_propagate_noise_and_bounded_effects_and_masks_drop_rows() {
        let src = SINGLE.replace(
            "  noise gaussian(sigma = 1)",
            r#"  bounded local : abs(delta) <= 2 along ones
  noise gaussian(sigma = 1)
  transform x => 2 * x"#,
        );
        let finding = run(&src);
        assert_eq!(
            finding.disposition.class_key(),
            "systematics_limited",
            "{finding:?}"
        );
        assert_eq!(number(&finding, "chi2_no_sys.lo"), q_int(9));
        assert_eq!(number(&finding, "chi2_with_sys.hi"), q_one());
        let masked =
            run(&AFFINE.replace("  value 6\n", "  value 6\n  select mask covariate 0 > 1\n"));
        assert_eq!(masked.disposition.class_key(), "compared", "{masked:?}");
    }

    #[test]
    fn comparator_gates_guard_model_selection_and_covariance() {
        for (src, reason) in [
            (
                AFFINE.replace("  predict y = y\n", ""),
                RefusalReason::MissingBridge,
            ),
            (
                SINGLE
                    .replace(
                        "compare agreement : obs ~ model.demo",
                        "compare agreement : obs ~ model",
                    )
                    .replace(
                        "predict demo = theta",
                        "predict demo = theta\n  predict duplicate {\n    demo = theta\n  }",
                    ),
                RefusalReason::AmbiguousBridge,
            ),
            (
                SINGLE.replace("sigma = 1", "sigma = 0"),
                RefusalReason::NonPositiveDefiniteCovariance,
            ),
            (
                SINGLE.replace("  noise", "  select truncate observed x < 5\n  noise"),
                RefusalReason::UnconsumedBias,
            ),
            (
                SINGLE
                    .replace(
                        "measurement obs",
                        "assumption o.model : ontology\ninference obs",
                    )
                    .replace(
                        "  noise gaussian(sigma = 1)",
                        "  noise gaussian(sigma = 1)\n  conditioned on model requires o.model",
                    ),
                RefusalReason::IncompatibleConditioning,
            ),
        ] {
            let finding = run(&src);
            assert!(
                matches!(finding.disposition, Disposition::Blocked {
                reason: actual, .. } if actual == reason),
                "{finding:?}"
            );
        }
        let free = run(&SINGLE.replace(
            "  noise",
            "  bounded free : abs(delta) <= inf along ones\n  noise",
        ));
        assert_eq!(free.disposition.class_key(), "non_identifiable");
        let inactive = run(&SINGLE.replace(
            "  noise",
            "  bounded free : abs(delta) <= inf along 0\n  noise",
        ));
        assert_core(&inactive, "obs", 1);
    }

    #[test]
    fn bounded_witness_follows_the_forward_model_sign() {
        let src = SINGLE
            .replace("value 3", "value 1")
            .replace("chi2 <= 1", "chi2 <= 1/2")
            .replace(
                "  noise",
                "  bounded local : abs(delta) <= 2 along ones\n  noise",
            );
        let fits = run(&src);
        assert_eq!(
            fits.disposition.class_key(),
            "systematics_limited",
            "{fits:?}"
        );
        let delta = number(&fits, "witness.systematic.obs.local");
        assert_eq!(delta, q_int(1));
        assert_eq!(number(&fits, "chi2_with_sys.hi"), q_zero());
        let replay = run(&SINGLE.replace(
            "value 3",
            &format!("value {}", q_canonical(&(q_one() - &delta))),
        ));
        assert_eq!(replay.disposition.class_key(), "compared", "{replay:?}");
        assert_eq!(number(&replay, "chi2"), q_zero());
    }

    #[test]
    fn unbounded_directions_are_profiled_before_declaring_non_identifiability() {
        let src = r#"
role a : Dimensionless
measurement obs_a : a as Dimensionless {
  value 0
  bounded free : abs(delta) <= inf along ones
  noise gaussian(sigma = 1)
}
role b : Dimensionless
measurement obs_b : b as Dimensionless {
  value 10
  noise gaussian(sigma = 1)
}
theory model {
  param theta : Dimensionless
  predict a = theta
  predict b = theta
}
compare agreement : obs_a, obs_b ~ model
  at theta = 0
  accept chi2 <= 4
  by consistency_graph
"#;
        let conflict = run(src);
        assert_core(&conflict, "obs_b", 1);
        assert_eq!(bounds(&conflict, "chi2_min").lo, q_int(100));
        let absorbed = run(&src.replace("value 10", "value 1"));
        assert_eq!(
            absorbed.disposition.class_key(),
            "non_identifiable",
            "{absorbed:?}"
        );
        let both = run(&src.replace(
            "  value 10\n",
            "  value 10\n  bounded twin : abs(delta) <= inf along 2\n",
        ));
        assert_eq!(both.disposition.class_key(), "non_identifiable", "{both:?}");
    }

    #[test]
    fn bounded_gaussian_profiles_unbounded_shifts_against_the_budget() {
        let src = r#"
role a : Dimensionless
measurement obs_a : a as Dimensionless {
  value 0
  bounded free : abs(delta) <= inf along ones
  noise gaussian(sigma = 1)
}
measurement obs_b : a as Dimensionless {
  value 10
  noise gaussian(sigma = 1)
}
theory model {
  param theta : Dimensionless
  predict a = theta
}
compare agreement : obs_a, obs_b ~ model
  at theta = 0
  accept chi2 <= 1
  by bounded_gaussian
"#;
        let conflict = run(src);
        assert!(
            matches!(
                conflict.disposition,
                Disposition::Evaluated {
                    outcome: Outcome::Conflict {
                        kind: ConflictKind::DeclaredBudgetExceeded,
                        ..
                    }
                }
            ),
            "{conflict:?}"
        );
        assert_eq!(number(&conflict, "chi2_profiled.lo"), q_int(100));
        let absorbed = run(&src
            .replace("value 0", "value 99")
            .replace("value 10", "value 0")
            .replace("value 99", "value 10"));
        assert_eq!(
            absorbed.disposition.class_key(),
            "non_identifiable",
            "{absorbed:?}"
        );
        let boxed = run(&src.replace(
            "  value 10\n",
            "  value 10\n  bounded drift : abs(delta) <= 9.5 along ones\n",
        ));
        assert_eq!(number(&boxed, "chi2_profiled.lo"), q_rat(1, 4));
        assert_eq!(boxed.disposition.class_key(), "non_identifiable");
    }

    #[test]
    fn undefined_models_are_refused_before_non_identifiability() {
        let src = SINGLE
            .replace(
                "  noise",
                "  bounded free : abs(delta) <= inf along ones\n  noise",
            )
            .replace("predict demo = theta", "predict demo = 1 / theta");
        let undefined = run(&src);
        assert!(
            matches!(
                undefined.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::DomainViolation,
                    ..
                }
            ),
            "{undefined:?}"
        );
        let defined = run(&src.replace("theta = 0", "theta = 1"));
        assert_eq!(
            defined.disposition.class_key(),
            "non_identifiable",
            "{defined:?}"
        );
    }

    #[test]
    fn dimensional_budgets_are_refused_by_the_kernel() {
        let src = SINGLE.replace("chi2 <= 1", "chi2 <= 1 km");
        let file = SourceFile::new("network.plumb", src);
        let parsed = plumb::syntax::parser::parse(&file);
        let (resolved, _) = plumb::syntax::resolve::resolve_modules(&[parsed.module]);
        let (elab, diags) = plumb::check::elaborate(
            resolved,
            std::slice::from_ref(&file),
            &MemoryStore::default(),
        );
        assert!(
            diags
                .iter()
                .any(|d| d.code == plumb::syntax::diag::Code::DimensionMismatch)
        );
        let finding = evaluate_consistency_graph(&elab, &elab.resolved.compares["agreement"]);
        assert!(
            matches!(&finding.disposition, Disposition::Blocked {
                reason: RefusalReason::IncompatibleConditioning, detail, .. } if detail.contains("dimensionless")),
            "{finding:?}"
        );
    }

    #[test]
    fn raw_artifact_and_covariance_shape_refusals_are_distinct() {
        let src = SINGLE
            .replace(
                "measurement obs",
                r#"artifact obs_axes : Axes from "axes.json" rows 2
artifact cov : Matrix from "cov.json" axes obs_axes
measurement obs"#,
            )
            .replace("sigma = 1", "cov = cov");
        let missing = run(&src);
        assert!(
            matches!(
                missing.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::MissingAsset,
                    ..
                }
            ),
            "{missing:?}"
        );
        let axes =
            br#"{"schema_version":"plumb.axis_manifest/v1","id":"axes","items":[{"id":"a","role":"demo","unit":"Dimensionless","coordinate":"z=0"},{"id":"b","role":"demo","unit":"Dimensionless","coordinate":"z=1"}]}"#;
        let axis_sha = format!("{:x}", Sha256::digest(axes));
        let cov = format!(
            r#"{{"schema_version":"plumb.matrix/v1","id":"cov","axis_manifest_sha256":"{axis_sha}","labels":["a","b"],"includes":[],"entries":[["1","0"],["0","1"]]}}"#
        );
        let mut store = MemoryStore::default();
        store.insert_path("axes.json", axis_sha, axes.to_vec());
        store.insert_path(
            "cov.json",
            format!("{:x}", Sha256::digest(cov.as_bytes())),
            cov.into_bytes(),
        );
        let mismatch = checked_finding(check(&[SourceFile::new("network.plumb", &src)], &store));
        assert!(
            matches!(
                mismatch.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::AxisMismatch,
                    ..
                }
            ),
            "{mismatch:?}"
        );
    }

    #[test]
    fn adaptive_comoving_distance_meets_relative_tolerance_in_metres() {
        let program = crate::evaluate::compare::tests::empty_program();
        let ctx = Ctx::new(&program);
        let unit = UnitScale::one();
        let ev = Ev::root(&ctx, None, &unit);
        let globals = Env::<V>::new();
        let graph = GraphEval::new(ev, ev.theory, &globals);
        let expr = crate::evaluate::compare::tests::resolved_expr(
            "integral(z in range(0, 1), (299792458 m/s) / (2.2685e-18 Hz) / sqrt(0.3 * (1+z)^3 + 0.7))",
            "",
            "",
        );
        let distance = graph
            .eval(&expr, &globals)
            .unwrap()
            .into_real()
            .unwrap()
            .iv();
        let reference = ev.real(&expr, &globals).unwrap().iv();
        assert!(distance.lo <= reference.hi && reference.lo <= distance.hi);
        assert!(distance.width() <= &distance.hi * q_rat(1, 1 << 40));
    }

    #[test]
    fn a_parameter_width_dominated_integral_keeps_its_initial_enclosure() {
        let program = crate::evaluate::compare::tests::empty_program();
        let unit = UnitScale::one();
        let expr = crate::evaluate::compare::tests::resolved_expr(
            "exp(z) * amplitude",
            "z : Dimensionless, amplitude : Dimensionless",
            "",
        );
        let run = |start| {
            let ctx = Ctx::new(&program);
            ctx.steps.set(start);
            let globals = Env::<V>::new();
            let graph = GraphEval::new(Ev::root(&ctx, None, &unit), None, &globals);
            let locals = Env::from([(
                "amplitude".into(),
                V::new(Real::Approx(Interval::new(q_one(), q_int(2)))),
            )]);
            let integral = graph
                .quadrature(
                    "z",
                    &expr,
                    &Env::new(),
                    &locals,
                    (&Real::int(0), &Real::int(1)),
                    &QuadTolerance {
                        abs: q_zero(),
                        rel: q_rat(1, 1 << 40),
                    },
                )
                .unwrap()
                .0
                .iv();
            (integral, ctx.steps.get() - start)
        };
        let (budgeted, base_cost) = run(plumb::evaluate::compare::MAX_EVAL_STEPS / 2);
        let (unbudgeted, cost) = run(0);
        assert_eq!(budgeted, unbudgeted);
        assert_eq!(cost, base_cost);
    }

    #[test]
    fn parameter_free_calls_outlive_a_parameter_box() {
        let source = SourceFile::new(
            "stable.plumb",
            "theory model {\n  param amplitude : Dimensionless\n  def scaled(x : Dimensionless) = amplitude * x\n}\ndef square(x : Dimensionless) = x * x\ndef twice(x : Dimensionless) = square(x) + square(x)",
        );
        let (program, diagnostics) =
            plumb::syntax::resolve::resolve_modules(
                &[plumb::syntax::parser::parse(&source).module],
            );
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        let (program, _) =
            plumb::check::elaborate(program, &[source], &plumb::check::MemoryStore::default());
        let unit = UnitScale::one();
        let theory = &program.resolved.theories["model"];
        let mut ctx = Ctx::new(&program);
        let mut evaluate = |text: &str, amplitude: i128| {
            ctx.set_globals(BTreeMap::from([("amplitude".into(), Real::int(amplitude))]));
            ctx.forget_parameter_calls();
            let mut ev = Ev::root(&ctx, None, &unit);
            ev.theory = Some(theory);
            ev.parameter_theory = Some(theory);
            let expr = crate::evaluate::compare::tests::resolved_expr(
                text,
                "",
                "def twice(x : Dimensionless) = x\ndef scaled(x : Dimensionless) = x",
            );
            let start = ctx.steps.get();
            let value = ev.real(&expr, &Env::new()).unwrap().iv();
            (value, ctx.steps.get() - start)
        };
        let (first, work) = evaluate("twice(3)", 1);
        let (again, cached) = evaluate("twice(3)", 2);
        assert_eq!(first, again);
        assert!(cached < work, "{cached} vs {work}");
        assert_eq!(evaluate("scaled(3)", 1).0, Interval::point(q_int(3)));
        assert_eq!(evaluate("scaled(3)", 2).0, Interval::point(q_int(6)));
        assert_eq!(evaluate("twice(scaled(1))", 2).0, Interval::point(q_int(8)));
        assert_eq!(
            evaluate("twice(scaled(1))", 3).0,
            Interval::point(q_int(18))
        );
    }

    #[test]
    fn quadrature_memo_reuses_captured_boxes_across_evaluation_contexts() {
        let source = SourceFile::new(
            "memo.plumb",
            "theory model {\n  param amplitude : Dimensionless\n  param unused : Dimensionless\n  def rate(x : Dimensionless) = amplitude * exp(x)\n}",
        );
        let (program, diagnostics) =
            plumb::syntax::resolve::resolve_modules(
                &[plumb::syntax::parser::parse(&source).module],
            );
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        let (program, _) =
            plumb::check::elaborate(program, &[source], &plumb::check::MemoryStore::default());
        let unit = UnitScale::one();
        for evaluator in [IntegralEvaluator::Graph, IntegralEvaluator::Comparison] {
            let memo = IntegralMemo::default();
            let evaluate = |text: &str, amplitude, unused| {
                let mut ctx = Ctx::new(&program);
                let parameters = BTreeMap::from([
                    ("amplitude".into(), Real::from_interval(amplitude)),
                    ("unused".into(), Real::int(unused)),
                ]);
                match evaluator {
                    IntegralEvaluator::Graph => ctx.graph_integrals = memo.clone(),
                    IntegralEvaluator::Comparison => {
                        ctx.use_graph_quadrature(&memo);
                        ctx.set_globals(parameters.clone());
                    }
                }
                let globals = parameters
                    .into_iter()
                    .map(|(name, value)| (name, V::new(value)))
                    .collect();
                let mut ev = Ev::root(&ctx, None, &unit);
                ev.theory = Some(&program.resolved.theories["model"]);
                ev.parameter_theory = Some(&program.resolved.theories["model"]);
                let expr = crate::evaluate::compare::tests::resolved_expr(
                    text,
                    "",
                    "def rate(t : Dimensionless) = t",
                );
                let env = Env::new();
                let value = match evaluator {
                    IntegralEvaluator::Graph => GraphEval::new(ev, ev.theory, &globals)
                        .eval(&expr, &env)
                        .and_then(V::into_real),
                    IntegralEvaluator::Comparison => ev.real(&expr, &env),
                };
                (value.map(|v| v.iv()), ctx.steps.get())
            };
            let source = "let bias = 1 in integral(t in range(0, 1), rate(t) + bias)";
            let small = Interval::new(q_one(), q_int(2));
            let large = Interval::new(q_int(10), q_int(20));
            let (first, work) = evaluate(source, small.clone(), 7);
            let (repeat, cached_work) = evaluate(source, small.clone(), 8);
            let (different, _) = evaluate(source, large, 8);
            let (different_end, _) = evaluate(
                &source.replace("range(0, 1)", "range(0, 2)"),
                small.clone(),
                8,
            );
            let first = first.unwrap();
            assert_eq!(first, repeat.unwrap());
            assert!(cached_work * 10 < work, "{cached_work} vs {work}");
            assert!(first.hi < different.unwrap().lo);
            assert!(first.hi < different_end.unwrap().lo);
            let singular = source.replace("rate(t) + bias", "rate(t) / (t - 1/2)");
            assert!(evaluate(&singular, small, 8).0.is_err());
        }
    }

    #[test]
    fn ordinary_quadrature_encloses_interval_limits_and_orientation() {
        let program = crate::evaluate::compare::tests::empty_program();
        let ctx = Ctx::new(&program);
        let unit = UnitScale::one();
        let ev = Ev::root(&ctx, None, &unit);
        let env = Env::from([
            (
                "a".into(),
                V::new(Real::from_interval(Interval::new(q_one(), q_int(2)))),
            ),
            (
                "b".into(),
                V::new(Real::from_interval(Interval::new(q_int(3), q_int(4)))),
            ),
        ]);
        let eval = |text| {
            let expr = crate::evaluate::compare::tests::resolved_expr(
                text,
                "a : Dimensionless, b : Dimensionless",
                "",
            );
            ev.real(&expr, &env).map(|v| v.iv())
        };
        let forward = eval("integral(x in range(a, b), 1 / x)").unwrap();
        let reverse = eval("integral(x in range(b, a), 1 / x)").unwrap();
        let range = Interval::new(q_rat(3, 2), q_int(4)).ln().unwrap();
        assert!(forward.lo.is_positive());
        assert!(forward.lo <= range.lo && range.hi <= forward.hi);
        assert!(reverse.lo <= -range.hi && -range.lo <= reverse.hi);
        assert!(eval("integral(x in range(-a, b), 1 / x)").is_err());
        let nested = eval("integral(x in range(0, 1), integral(y in range(0, x), y))").unwrap();
        assert_eq!(nested, Interval::point(q_rat(1, 6)));
    }

    #[test]
    fn root_prediction_checks_shared_theory_boxes_and_refuses_unbracketed_roots() {
        let source = SINGLE
            .replace(
                "predict demo = theta",
                "def geometry = certified_root(x in range(1, 2), x^6 + theta*x^3 - 18)\n  predict demo = geometry",
            )
            .replace("value 3", "value 1.53")
            .replace("sigma = 1", "sigma = 0.05");
        let boxed = source.replace("theta = 0", "theta in [1, 2]\n  witness theta = 1.5");
        let pass = run(&boxed);
        assert_eq!(pass.disposition.class_key(), "compared", "{pass:?}");
        let conflict = run(&boxed.replace("value 1.53", "value 3"));
        assert_eq!(conflict.disposition.class_key(), "conflict", "{conflict:?}");

        let point = source.replace("theta = 0", "theta = 1.5");
        for method in ["consistency_graph", "gaussian_ldlt"] {
            let source = point.replace("consistency_graph", method);
            let pass = run(&source);
            assert_eq!(pass.disposition.class_key(), "compared", "{pass:?}");
            let invalid = run(&source.replace(" - 18", " - 180"));
            assert!(
                matches!(
                    invalid.disposition,
                    plumb::domain::Disposition::Blocked {
                        reason: RefusalReason::DomainViolation,
                        ref detail,
                        ..
                    } if detail.contains("could not certify opposite endpoint signs")
                ),
                "{invalid:?}"
            );
        }
    }

    #[test]
    fn point_quadrature_resolves_a_tight_margin_and_rejects_a_singular_integrand() {
        let source = SINGLE
            .replace(
                "predict demo = theta",
                "predict demo = integral(z in range(0, 1), exp(z)) + theta",
            )
            .replace("value 3", "value 0");
        let threshold = "2.95249244201";
        let conflict = run(&source.replace("chi2 <= 1", &format!("chi2 <= {threshold}")));
        assert_eq!(conflict.disposition.class_key(), "conflict", "{conflict:?}");
        let pass = run(&source.replace("chi2 <= 1", "chi2 <= 3"));
        assert_eq!(pass.disposition.class_key(), "compared", "{pass:?}");
        let refused = run(&source.replace("exp(z)", "1 / sqrt(z - 1/2)"));
        assert!(
            matches!(
                refused.disposition,
                plumb::domain::Disposition::Blocked {
                    reason: RefusalReason::DomainViolation,
                    ..
                }
            ),
            "{refused:?}"
        );
    }

    #[test]
    fn interval_expression_evaluation_handles_functions_and_variable_integral_limits() {
        let src = SINGLE
            .replace(
                "  predict demo = theta",
                "  predict demo = integral(z in range(0, theta), exp(z))",
            )
            .replace("value 3", "value 1.7")
            .replace("theta = 0", "theta in [0, 2]")
            .replace("chi2 <= 1", "chi2 <= 1/100");
        let finding = run(&src);
        assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
        assert!(number(&finding, "chi2.hi") <= q_rat(1, 100));

        let conflict = run(&src
            .replace("theta in [0, 2]", "theta in [1, 2]")
            .replace("value 1.7", "value 1"));
        assert_core(&conflict, "obs", 1);
        assert!(bounds(&conflict, "chi2_min").lo > q_rat(1, 100));

        let powered = run(&SINGLE
            .replace(
                "  predict demo = theta",
                "  predict demo = sqrt(4) + ln(exp(0)) + log10(100) - abs(-1) + 10^theta - 1",
            )
            .replace("theta = 0", "theta in [-1, 1]")
            .replace("chi2 <= 1", "chi2 <= 1/100"));
        assert_eq!(powered.disposition.class_key(), "compared", "{powered:?}");

        let flrw = run(&format!(
            "import std.cosmology.flrw\n{}",
            SINGLE
                .replace(
                    "  predict demo = theta",
                    "  predict demo = I_flat(theta, 0.3)"
                )
                .replace("value 3", "value 0.77")
                .replace("theta = 0", "theta in [0, 2]")
                .replace("chi2 <= 1", "chi2 <= 1/10000")
        ));
        assert_eq!(flrw.disposition.class_key(), "compared", "{flrw:?}");
    }

    #[test]
    fn circularity_follows_the_selected_arms_and_their_sibling_reads() {
        let source = r#"
role probe.a
role probe.b
measurement anchor: probe.a = 5 +- 1
theory m {
  predict pair {
    probe.a = 5
    probe.b = anchor
  }
}
compare agreement: anchor ~ m accept chi2 <= 1 by consistency_graph
"#;
        assert_eq!(run(source).disposition.class_key(), "compared");
        let conflict = run(&source.replace("probe.a = 5\n", "probe.a = 7\n"));
        assert_core(&conflict, "anchor", 1);
        let circular = run(&source.replace("probe.a = 5\n", "probe.a = probe.b\n"));
        assert!(
            matches!(
                circular.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::CircularCalibration,
                    ..
                }
            ),
            "{circular:?}"
        );
    }

    #[test]
    fn refuses_circular_calibration_and_aliased_derived_leaves() {
        let circular = run(r#"
theory M {
  param theta : Dimensionless
  predict a = theta + anchor - anchor
}
role a : Dimensionless
measurement anchor : a as Dimensionless {
  value 10
  noise gaussian(sigma = 1)
}
compare agreement : anchor ~ M
  at theta in [0, 20]
  accept chi2 <= 4
  by consistency_graph
"#);
        assert!(
            matches!(
                circular.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::CircularCalibration,
                    ..
                }
            ),
            "{circular:?}"
        );

        let aliased = run(r#"
theory M {
  param theta : Dimensionless
  predict a = theta
  predict b = theta + 1
}
role a : Dimensionless
measurement base : a as Dimensionless {
  value 10
  noise gaussian(sigma = 1)
}
role b : Dimensionless
measurement shifted : b as Dimensionless {
  value base + 1
}
compare agreement : base, shifted ~ M
  at theta in [0, 20]
  accept chi2 <= 4
  by consistency_graph
"#);
        assert!(
            matches!(
                aliased.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::UnknownDatasetDependence,
                    ..
                }
            ),
            "{aliased:?}"
        );
    }

    #[test]
    fn parsec_residual_interval_enclosure_and_si_systematic_witness() {
        // 2 pc observed vs 1 pc model with sigma = 1e16 m: exact chi2 ~= 9.521406136954...
        // Using a budget inside the parsec enclosure interval must never certify a false Conflict.
        let pc_iv = plumb::evaluate::num::unit_symbol_scale(
            &plumb::syntax::resolve::resolve_modules(&[]).0.units,
            "pc",
        )
        .unwrap()
        .interval()
        .unwrap();
        let sigma = q_int(10_000_000_000_000_000);
        let lo_chi2 = (&pc_iv.lo / &sigma) * (&pc_iv.lo / &sigma);
        let hi_chi2 = (&pc_iv.hi / &sigma) * (&pc_iv.hi / &sigma);
        let mid_budget = (&lo_chi2 + &hi_chi2) / q_int(2);
        let budget_str = q_canonical(&mid_budget);
        let tight = format!(
            r#"
theory M {{
  param d : m
  predict dist = d
}}
role dist : m
measurement obs : dist as m {{
  value 2 pc
  noise gaussian(sigma = 1e16 m)
}}
compare agreement : obs ~ M
  at d = 1 pc
  accept chi2 <= {budget_str}
  by consistency_graph
"#
        );
        let finding = run(&tight);
        assert_ne!(
            finding.disposition.class_key(),
            "conflict",
            "parsec enclosure straddling the budget must not certify a false conflict: {finding:?}"
        );

        // A 2 Mpc systematic shift witness must be reported in SI meters, matching parameter witnesses.
        let sys_src = r#"
theory M {
  param d : Mpc
  predict dist = d
}
role dist : Mpc
measurement obs : dist as Mpc {
  value   2 Mpc
  noise   gaussian(sigma = 0.1 Mpc)
  bounded local : abs(delta) <= 3 Mpc along 1
}
compare agreement : obs ~ M
  at d = 0 Mpc
  accept chi2 <= 1
  by consistency_graph
"#;
        let sys_finding = run(sys_src);
        assert_eq!(
            sys_finding.disposition.class_key(),
            "systematics_limited",
            "{sys_finding:?}"
        );
        let witness = bounds(&sys_finding, "witness.systematic.obs.local");
        assert!(witness.lo < witness.hi);
        assert!(witness.lo <= pc_iv.hi * q_int(2_000_000));
        assert!(witness.hi >= pc_iv.lo * q_int(2_000_000));
        assert_eq!(number(&sys_finding, "chi2_no_sys.lo"), q_int(400));
        assert_eq!(number(&sys_finding, "chi2_with_sys.hi"), q_zero());
        let json = serde_json::to_value(&sys_finding).unwrap();
        assert!(json["disposition"]["outcome"].get("enclosure").is_none());
        assert_eq!(
            serde_json::from_value::<Finding>(json).unwrap(),
            sys_finding
        );
    }

    #[test]
    fn marginal_budget_projection_respects_joint_covariance() {
        let mut source = String::from(
            "role linear: Dimensionless\nrole square: Dimensionless\nrole fixed: Dimensionless\n\
             theory m { param x in [0,4]\n predict linear = x\n predict square = x^2\n predict fixed = 0 }\n\
             measurement a: linear = 0 +- 1\nmeasurement b: square = 9 +- 1\n\
             correlated pair: a, b cov 0.5\n",
        );
        let mut observations = vec![String::from("a"), String::from("b")];
        for i in 0..63 {
            source.push_str(&format!("measurement pad{i}: fixed = 0 +- 1\n"));
            observations.push(format!("pad{i}"));
        }
        source.push_str(&format!(
            "compare agreement: {} ~ m\n accept a.chi2 <= 1\n accept b.chi2 <= 1\n by consistency_graph\n",
            observations.join(", ")
        ));
        // The principal blocks give x in [0, 1] and x^2 in [8, 10].
        let conflict = run(&source);
        assert!(
            matches!(
                &conflict.disposition,
                Disposition::Evaluated { outcome: Outcome::Conflict { witness, .. } }
                    if witness.contains("core [a,b]: the budget projections on x are disjoint")
            ),
            "{conflict:?}"
        );
        let pass = run(&source.replace("square = 9 +- 1", "square = 1 +- 1"));
        assert_eq!(pass.disposition.class_key(), "compared");
        let invalid = run(&source.replace("cov 0.5", "cov 2"));
        assert!(matches!(
            invalid.disposition,
            Disposition::Blocked {
                reason: RefusalReason::NonPositiveDefiniteCovariance,
                ..
            }
        ));
    }

    #[test]
    fn marco_budget_caps_independent_pair_conflicts_cleanly() {
        // 12 independent conflicting pairs generate 2^12 = 4096 maximal feasible seeds.
        // The deterministic solve/seed/step budgets must bound runtime and mark complete=false.
        let k = 12usize;
        let mut roles = String::new();
        let mut meas = String::new();
        let mut params = String::new();
        let mut predicts = String::new();
        let mut obs = Vec::new();
        for i in 0..k {
            roles.push_str(&format!("role r{i:02} : Dimensionless\n"));
            meas.push_str(&format!(
                "measurement a{i:02} : r{i:02} = 0 +- 1 {{}}\nmeasurement b{i:02} : r{i:02} = 3 +- 1 {{}}\n"
            ));
            params.push_str(&format!("  param x{i:02} in [-5, 5]\n"));
            predicts.push_str(&format!("  predict r{i:02} = x{i:02}\n"));
            obs.push(format!("a{i:02}"));
            obs.push(format!("b{i:02}"));
        }
        let src = format!(
            "{roles}{meas}theory t {{\n{params}{predicts}}}\ncompare agreement : {} ~ t\n  accept chi2 <= 1\n  by consistency_graph\n",
            obs.join(", ")
        );
        let finding = run(&src);
        assert_eq!(finding.disposition.class_key(), "conflict");
        assert_eq!(finding.measures["conflict_cores.complete"], "false");
        assert!(
            !finding.measures["conflict_cores"]
                .as_str()
                .unwrap()
                .is_empty(),
            "at least one certified minimal core must be reported before hitting the budget"
        );
        assert_eq!(finding.measures["conflict_core.minimal"], "proved");
    }

    #[test]
    fn marco_shared_bb_budget_bounds_nonlinear_pair_conflicts() {
        // 6 conflicting pairs with a nonlinear model (`x*y + exp(y) - exp(y)`) must hit the
        // shared B&B node budget quickly instead of running 512 independent 4096-node solves.
        let mut meas = String::new();
        let mut obs = Vec::new();
        for i in 0..6 {
            meas.push_str(&format!(
                "measurement a{i} : r = 0 +- 1 {{}}\nmeasurement b{i} : r = 3 +- 1 {{}}\n"
            ));
            obs.push(format!("a{i}"));
            obs.push(format!("b{i}"));
        }
        let src = format!(
            "role r : Dimensionless\n{meas}theory t {{\n  param x in [-5, 5]\n  param y in [-1, 1]\n  predict r = x * y + exp(y) - exp(y)\n}}\ncompare agreement : {} ~ t\n  accept chi2 <= 1\n  by consistency_graph\n",
            obs.join(", ")
        );
        let finding = run(&src);
        assert_eq!(finding.disposition.class_key(), "conflict");
        assert_eq!(finding.measures["conflict_cores.complete"], "false");
        assert!(
            !finding.measures["conflict_core"]
                .as_str()
                .unwrap()
                .is_empty()
        );
    }

    fn unresolved_detail(finding: &Finding, expected: UnresolvedReason) -> String {
        match &finding.disposition {
            Disposition::Evaluated {
                outcome: Outcome::Unresolved { reason, detail },
            } if *reason == expected => detail.clone(),
            other => panic!("expected unresolved {expected:?}, found {other:?}"),
        }
    }

    // (e^theta - 1) / theta exceeds 3/2 theta on [19/10, 21/10], though enclosures over
    // [19/10, 2] cannot show it, and stays below 3 until just above 19/10.
    const GUARDED_INTEGRAL: &str = r#"
role demo : Dimensionless
measurement obs : demo as Dimensionless {
  value 2
  noise gaussian(sigma = 1)
}
def gain(theta : Dimensionless) : Dimensionless when integral(t in range(0, 1), exp(theta * t)) > 3/2 * theta = theta
theory model {
  param theta : Dimensionless
  predict demo = gain(theta)
}
compare agreement : obs ~ model.demo
  at theta in [19/10, 21/10]
  accept chi2 <= 1
  by consistency_graph
"#;

    #[test]
    fn guard_refinement_certifies_integral_guards_over_split_boxes() {
        assert_eq!(run(GUARDED_INTEGRAL).disposition.class_key(), "compared");

        let cap = SearchCap::ValidatedBoxes;
        let search = SearchBudget::default().with_limit(cap, 1).unwrap();
        let exhausted = run_with_budget(GUARDED_INTEGRAL, &search);
        let detail = unresolved_detail(&exhausted, UnresolvedReason::WorkLimit);
        assert!(detail.contains(cap.name()), "{detail}");
        assert!(
            detail.contains("domain guard could not be certified for `gain`"),
            "{detail}"
        );

        let partly_false = run(&GUARDED_INTEGRAL.replace("> 3/2 * theta", "> 3"));
        let detail = unresolved_detail(&partly_false, UnresolvedReason::BoundTooLoose);
        assert!(
            detail.contains("domain guard failed for `gain` in a subbox of the outer domain"),
            "{detail}"
        );
    }

    #[test]
    fn guard_refinement_covers_the_slsn_period_box_with_or_without_a_witness() {
        let source = r#"
import std.astronomy.supernovae.slsn_magnetar
role probe.phase : d
measurement located : probe.phase as d {
  value 32.98 d
  noise gaussian(sigma = 0.1 d)
}
theory engine {
  param period : ms
  predict probe.phase = slsn_certified_phase(period, 1e14 gauss, 5 Msun, 10000 km/s, 0.1 cm^2/g, 6000 K)
}
compare agreement : located ~ engine
  at period in [1.9 ms, 2.1 ms]
  accept chi2 <= 4
  by consistency_graph
"#;
        let cap = SearchCap::ValidatedBoxes;
        let search = SearchBudget::default().with_limit(cap, 2).unwrap();
        let mut store = MemoryStore::default();
        store.pin_path(plumb::stdlib::STD_ARTIFACT_SEAL, "");
        for (path, bytes) in crate::support::fixtures::std_artifacts() {
            store.insert_hashed(
                format!("{}{path}", plumb::stdlib::STD_ARTIFACT_PREFIX),
                bytes,
            );
        }
        let run = |source: &str| {
            let prepared = plumb::check::prepare(
                &[SourceFile::new("network.plumb", source)],
                &plumb::syntax::resolve::std_modules(),
                &store,
                None,
            )
            .unwrap();
            evaluate_consistency_graph_with_budget(
                &prepared.program,
                &prepared.program.resolved.compares["agreement"],
                &search,
            )
        };
        // A supplied point is certified first, but never stands in for the whole period box.
        let unwitnessed = run(source);
        let witnessed = run(&source.replace(
            "at period in [1.9 ms, 2.1 ms]",
            "at period in [1.9 ms, 2.1 ms]\n  witness period = 2 ms",
        ));
        for finding in [&unwitnessed, &witnessed] {
            unresolved_detail(finding, UnresolvedReason::WorkLimit);
        }
        assert_eq!(unwitnessed.disposition, witnessed.disposition);
    }

    #[test]
    fn guard_refinement_certifies_root_over_integral_without_discarding_leibniz() {
        // A guard invoking certified_root over an integral whose slope needs Leibniz refinement.
        let source = r#"
role demo : Dimensionless
measurement obs : demo as Dimensionless {
  value 1.25
  noise gaussian(sigma = 0.25)
}
def guarded_root(a : Dimensionless) : Dimensionless
  when certified_root(x in range(1/2, 2), integral(t in range(0, 1), exp(a * x * t)) - 2) > 1
  = certified_root(x in range(1/2, 2), integral(t in range(0, 1), exp(a * x * t)) - 2)
theory model {
  param a : Dimensionless
  predict demo = guarded_root(a)
}
compare agreement : obs ~ model.demo
  at a in [1, 1]
  accept chi2 <= 4
  by consistency_graph
"#;
        assert_eq!(run(source).disposition.class_key(), "compared");
    }

    #[test]
    fn exact_search_midpoint_witness_and_rejection_diagnostics_work() {
        // Restricted theory with a bounded systematic solved via the midpoint witness fallback.
        let witness_src = r#"
role demo : Dimensionless
bounded shift : abs(delta) <= 2
measurement obs : demo as Dimensionless {
  value 0
  noise gaussian(sigma = 1)
  shared shift along 1
}
theory model {
  param x : Dimensionless
  where x >= -1
  predict demo = x + 3
}
compare agreement : obs ~ model.demo
  at x in [-1, 1]
  accept chi2 <= 1
  by consistency_graph
"#;
        let finding = run(witness_src);
        assert_eq!(finding.disposition.class_key(), "systematics_limited");

        // When exact-search points hit a domain error at an indivisible point, report the cause.
        let domain_src = r#"
role demo : Dimensionless
measurement obs : demo as Dimensionless {
  value 0
  noise gaussian(sigma = 1)
}
theory model {
  param x : Dimensionless
  predict demo = sqrt(x - 2)
}
compare agreement : obs ~ model.demo
  at x = 0
  accept chi2 <= 1
  by consistency_graph
"#;
        let finding = run(domain_src);
        assert!(
            matches!(
                finding.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::DomainViolation,
                    ref detail,
                    ..
                } if detail.contains("square root")
            ),
            "{finding:?}"
        );
    }
}
