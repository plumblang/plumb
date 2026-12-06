use super::*;

#[test]
fn empirical_centres_need_uncertainty_on_both_sides_and_through_value_edges() {
    let src = r#"
role field: T
assumption stat.fixed_reference: StatisticalModel
assumption stat.hypothetical_repeatability: StatisticalModel
def published_centre: T = 3.17e-3 T
inference raw: field { value published_centre }
measurement observed: field = 3.40e-3 +- 0.02e-3 T
inference affine: field { value 2 * raw - published_centre }
inference nonlinear: field { value (raw / published_centre)^2 * published_centre }
prediction stacked: field { value affine derived from raw }
inference local_noise: field = 3.17e-3 +- 0.17e-3 T {
  assuming stat.hypothetical_repeatability
  derived from raw
}
inference late_noise: field {
  value affine
  noise gaussian(sigma = 0.17e-3 T) assuming stat.hypothetical_repeatability
}
prediction exact_curve: field { value published_centre derived from benchmark.illustration }
measurement covariate: field { value published_centre noise none assuming stat.fixed_reference }
prediction from_fixed: field { value (covariate / published_centre)^2 * published_centre derived from covariate }
inference late_exact: field { value affine noise none assuming stat.fixed_reference }
theory fixed { predict field = published_centre }
compare rhs: observed ~ raw accept chi2 <= 1 by gaussian_ldlt
compare lhs: raw ~ fixed accept chi2 <= 1 by gaussian_ldlt
compare affine_rhs: observed ~ stacked accept chi2 <= 1 by gaussian_ldlt
compare nonlinear_rhs: observed ~ nonlinear accept chi2 <= 1 by gaussian_ldlt
compare consumer_rhs: observed ~ late_noise accept chi2 <= 1 by gaussian_ldlt
compare consumer_lhs: late_noise ~ fixed accept chi2 <= 1 by gaussian_ldlt
compare cannot_erase: observed ~ late_exact accept chi2 <= 1 by gaussian_ldlt
compare modelled: observed ~ local_noise accept chi2 <= 2 by gaussian_ldlt
compare theory_curve: observed ~ exact_curve accept chi2 <= 1 by gaussian_ldlt
compare fixed_ref: observed ~ from_fixed accept chi2 <= 1 by gaussian_ldlt
"#;
    let fs = Case::new(src).run();
    for name in [
        "rhs",
        "lhs",
        "affine_rhs",
        "nonlinear_rhs",
        "consumer_rhs",
        "consumer_lhs",
        "cannot_erase",
    ] {
        let f = &fs[name];
        assert_eq!(
            blocked(f),
            (RefusalReason::UnspecifiedUncertainty, Some("raw".into())),
            "{name}"
        );
        assert_eq!(f.execution, ExecutionState::NotRun);
        assert!(!f.measures.keys().any(|k| k.starts_with("chi2")));
    }
    for name in ["theory_curve", "fixed_ref"] {
        assert_eq!(class(&fs[name]), "conflict");
        assert_eq!(measure(&fs[name], "chi2"), q("529/4"));
    }
    let premise = &fs["fixed_ref"].assumptions.assumptions["stat.fixed_reference"];
    assert_eq!(premise.introduced_by.as_deref(), Some("covariate"));
    assert_eq!(class(&fs["modelled"]), "compared");
    assert_eq!(measure(&fs["modelled"], "chi2"), q("529/293"));
    assert!(
        fs["modelled"]
            .assumptions
            .contains("stat.hypothetical_repeatability")
    );
}

#[test]
fn published_limit_and_gaussian_graph_refuse_unmodelled_counts() {
    let src = r#"
role count: Dimensionless
measurement tally: count { value 8 }
measurement endpoint: count { value 10 noise published_limit(confidence = 0.95) }
assumption regime.positive: RegimeApproximation
inference guarded: count = 9 +- 1 { conditioned on calibration requires regime.positive valid when predicted > 10 }
inference guarded_limit: count {
  value 10
  noise published_limit(confidence = 0.95)
  conditioned on calibration requires regime.positive valid when predicted > 10
}
compare gaussian_guard: guarded ~ tally assuming regime.positive by gaussian_ldlt
compare contour_guard: guarded_limit ~ tally assuming regime.positive by exclusion_contour
compare missing_grant: guarded ~ tally by gaussian_ldlt
inference estimate: count { value tally noise gaussian(sigma = 1) }
theory candidate {
  rate in [1, 10]
  predict count = rate
}
compare endpoint_check: endpoint ~ tally by exclusion_contour
compare profile: estimate ~ candidate accept chi2 <= 1 by consistency_graph
"#;
    let fs = Case::new(src).run();
    assert_eq!(
        blocked(&fs["gaussian_guard"]).0,
        RefusalReason::DomainViolation
    );
    assert_eq!(
        blocked(&fs["contour_guard"]).0,
        RefusalReason::DomainViolation
    );
    assert_eq!(
        blocked(&fs["missing_grant"]).0,
        RefusalReason::IncompatibleConditioning
    );
    for name in ["endpoint_check", "profile"] {
        let f = &fs[name];
        assert_eq!(
            blocked(f),
            (RefusalReason::UnspecifiedUncertainty, Some("tally".into()))
        );
        assert!(!f.measures.contains_key("excess"));
        assert!(!f.measures.contains_key("chi2_min.lo"));
    }
}

#[test]
fn validated_gaussian_refuses_unknown_vector_model_and_noisy_stack() {
    let n = plumb::evaluate::linalg::EXACT_LDLT_MAX_N + 1;
    let items: Vec<_> = (0..n)
        .map(|i| {
            serde_json::json!({
                "id":i.to_string(), "role":"flux", "unit":"1", "coordinate":""
            })
        })
        .collect();
    let axes =
        serde_json::json!({"schema_version":"plumb.axis_manifest/v1","id":"rows","items":items});
    let src = r#"
role flux: Dimensionless
artifact ax: Axes from "rows"
measurement measured: Vector[ax, Dimensionless] { value 3 noise gaussian(sigma = 1) }
inference unmodelled: Vector[ax, Dimensionless] { value 2 }
inference combined: Vector[ax, Dimensionless] { value unmodelled noise gaussian(sigma = 1) }
theory fixed { predict flux = 1 }
compare rhs: measured ~ unmodelled accept chi2 <= 1 by gaussian_ldlt
compare lhs: combined ~ fixed accept chi2 <= 1 by gaussian_ldlt
"#;
    let fs = Case::new(src)
        .blob("rows", axes.to_string().into_bytes())
        .run();
    for name in ["rhs", "lhs"] {
        let f = &fs[name];
        assert_eq!(
            blocked(f),
            (
                RefusalReason::UnspecifiedUncertainty,
                Some("unmodelled".into())
            )
        );
        assert!(!f.measures.contains_key("chi2.lo"));
    }
}

#[test]
fn incomplete_audit_block_cannot_claim_a_joint_test_of_the_missing_uncertainty() {
    let library = r#"
role count: Dimensionless
measurement tally: count { value 8 }
inference estimate: count { value tally noise gaussian(sigma = 1) }
scope frozen { check counts: estimate accept chi2 <= 1 }
"#;
    let report = plumb::check::audit_with_modules(
        &[SourceFile::new(
            "proposal.plumb",
            "theory proposal { rate in [1, 10] predict count = rate }",
        )],
        &BTreeMap::from([(
            "referee".into(),
            SourceFile::with_id(FileId(1), "referee.plumb", library),
        )]),
        &MemoryStore::default(),
        "proposal",
        "frozen",
        None,
    );
    assert_eq!(
        blocked(&report.findings["frozen::counts"]),
        (RefusalReason::UnspecifiedUncertainty, Some("tally".into()))
    );
    assert_eq!(
        report.audit_summary.unwrap().status,
        plumb::domain::AuditStatus::Incomplete
    );
}

#[test]
fn at_bindings_cannot_replace_an_observable_captured_in_a_definition() {
    let src = r#"
role level: Dimensionless
measurement raw: level { value 1 }
def hidden = raw
inference captured: level { value hidden noise gaussian(sigma = 1) }
measurement observed: level = 3 +- 1
compare agreement: observed ~ captured at raw = 1 by gaussian_ldlt
"#;
    let fs = Case::new(src).run();
    let f = &fs["agreement"];
    assert!(matches!(&f.execution, ExecutionState::Failed { error }
        if error.contains("observable `raw` must be passed as an explicit value input")));
    assert!(f.measures.is_empty());
    let explicit = src
        .replace("def hidden = raw", "def hidden(raw) = raw")
        .replace("value hidden noise", "value hidden(raw) noise");
    assert_eq!(
        blocked(&Case::new(&explicit).run()["agreement"]),
        (RefusalReason::UnspecifiedUncertainty, Some("raw".into()))
    );
    let fixed_argument = explicit.replace("value hidden(raw)", "value hidden(1)");
    assert_eq!(
        measure(&Case::new(&fixed_argument).run()["agreement"], "chi2"),
        q("2")
    );
}
