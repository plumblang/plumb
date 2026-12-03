use super::*;

const MODEL: &str = r#"
role counts: Dimensionless
nuisance norm: Dimensionless ~ gaussian(sigma = 3)
measurement reading: counts = 10 +- 1
inference calibration: counts { value 8 shared norm along 1 }
inference same: counts { value 10 shared norm along 1 }
inference reversed: counts { value 10 shared norm along -1 }
inference noisy_shared: counts = 10 +- 1 { shared norm along 1 }
inference box_only: counts { value 8 bounded offset: abs(delta) <= 2 along 1 }
inference unmodelled: counts { value 8 }
inference twice: counts { value calibration + calibration }
theory fixed { predict counts = 10 }
"#;

#[test]
fn covariance_of_the_residual_is_invariant_under_swapping_operands() {
    let source = format!(
        "{MODEL}{}",
        r#"
compare lhs: calibration ~ reading accept chi2 <= 1 by gaussian_ldlt
compare rhs: reading ~ calibration accept chi2 <= 1 by gaussian_ldlt
compare same_cal: calibration ~ noisy_shared accept chi2 <= 1 by gaussian_ldlt
compare same_cal_swapped: noisy_shared ~ calibration accept chi2 <= 1 by gaussian_ldlt
compare opposite: calibration ~ reversed accept chi2 <= 1 by gaussian_ldlt
compare opposite_swapped: reversed ~ calibration accept chi2 <= 1 by gaussian_ldlt
compare twice_used: twice ~ reading accept chi2 <= 1 by gaussian_ldlt
compare known: calibration ~ fixed accept chi2 <= 1 by gaussian_ldlt
compare graph: calibration ~ fixed accept chi2 <= 1 by consistency_graph
compare named: calibration, reading ~ fixed accept calibration.chi2 <= 1, reading.chi2 <= 1 by consistency_graph
compare box_lhs: box_only ~ reading accept chi2 <= 1 by bounded_gaussian
compare box_rhs: reading ~ box_only accept chi2 <= 1 by bounded_gaussian
"#
    );
    let fs = Case::new(&source).run();
    for (name, score, outcome) in [
        ("lhs", "2/5", "compared"),
        ("rhs", "2/5", "compared"),
        ("same_cal", "4", "conflict"),
        ("same_cal_swapped", "4", "conflict"),
        ("opposite", "1/9", "compared"),
        ("opposite_swapped", "1/9", "compared"),
        ("twice_used", "36/37", "compared"),
        ("known", "4/9", "compared"),
    ] {
        let f = &fs[name];
        assert_eq!(class(f), outcome, "{name}: {f:?}");
        assert_eq!(measure(f, "chi2"), q(score), "{name}");
    }
    assert_eq!(class(&fs["named"]), "compared");
    assert_eq!(class(&fs["graph"]), "compared", "{:?}", fs["graph"]);
    assert_eq!(measure(&fs["graph"], "chi2_min.lo"), q("4/9"));
    for name in ["box_lhs", "box_rhs"] {
        let f = &fs[name];
        assert_eq!(class(f), "systematics_limited");
        assert_eq!(
            (measure(f, "chi2.lo"), measure(f, "chi2.hi")),
            (q_zero(), q_int(16))
        );
    }
}

#[test]
fn missing_uncertainty_invalid_primitives_and_singular_residuals_refuse() {
    let src = format!(
        "{MODEL}{}",
        r#"
inference bad_sigma: counts = 10 +- 0
compare raw_lhs: unmodelled ~ reading by gaussian_ldlt
compare raw_rhs: reading ~ unmodelled by gaussian_ldlt
compare cancelled: calibration ~ same by gaussian_ldlt
compare cancelled_swapped: same ~ calibration by gaussian_ldlt
compare deterministic: box_only ~ fixed by bounded_gaussian
compare graph_singular: calibration, same ~ fixed accept chi2 <= 1 by consistency_graph
compare bad_primitive: bad_sigma ~ calibration by gaussian_ldlt
compare repeated_source: calibration ~ twice by gaussian_ldlt
"#
    );
    let fs = Case::new(&src).run();
    for name in ["raw_lhs", "raw_rhs"] {
        assert_eq!(
            blocked(&fs[name]),
            (
                RefusalReason::UnspecifiedUncertainty,
                Some("unmodelled".into())
            )
        );
    }
    for name in [
        "cancelled",
        "cancelled_swapped",
        "deterministic",
        "graph_singular",
        "bad_primitive",
    ] {
        assert_eq!(
            blocked(&fs[name]).0,
            RefusalReason::NonPositiveDefiniteCovariance,
            "{name}"
        );
        assert!(
            !fs[name].measures.keys().any(|k| k.starts_with("chi2")),
            "{name}"
        );
    }
    assert_eq!(
        blocked(&fs["repeated_source"]).0,
        RefusalReason::CircularCalibration
    );
}

#[test]
fn validated_vector_residuals_transform_both_signed_responses_and_units() {
    let n = crate::evaluate::linalg::EXACT_LDLT_MAX_N + 1;
    let items: Vec<_> = (0..n)
        .map(|i| {
            serde_json::json!({
                "id": format!("r{i}"), "role":"distance", "unit":"m", "coordinate":format!("z={i}")
            })
        })
        .collect();
    let axes =
        serde_json::json!({"schema_version":"plumb.axis_manifest/v1","id":"ax","items":items});
    let src = r#"
role distance: m
artifact ax: Axes from "rows"
artifact cells: Table from "cells" axes ax
nuisance norm: m ~ gaussian(sigma = 3 m)
nuisance local: m ~ gaussian(sigma = 3 m)
role auxiliary: m
inference local_calibration: auxiliary { value 8 m shared local along 1 }
inference coupled: auxiliary { value 8 m shared norm along 1 }
theory fixed {
  predict distance(z) = 10 m
  predict auxiliary = 10 m
}
measurement reading: Vector[ax, km] {
  value 0.010 km
  noise gaussian(sigma = 0.001 km)
  shared norm along -1
}
inference calibration: Vector[ax, m] { value 8 m shared norm along 1 }
compare lhs: calibration ~ reading accept chi2 <= 1 by gaussian_ldlt
compare rhs: reading ~ calibration accept chi2 <= 1 by gaussian_ldlt
compare graph: local_calibration, reading ~ fixed accept chi2 <= 1 by consistency_graph
compare no_floor: coupled, reading ~ fixed accept chi2 <= 1 by consistency_graph
compare singular_vector: calibration ~ fixed accept chi2 <= 1 by gaussian_ldlt
measurement repeat: Vector[ax, m] { value 7 m noise gaussian(sigma = 1 m) }
inference difference: Vector[ax, m] { value repeat - repeat }
inference restored: Vector[ax, m] {
  value repeat - repeat
  shared local along 1
  select mask covariate cells["z"] == 0
}
compare restored_floor: restored ~ fixed accept chi2 <= 11 by gaussian_ldlt
compare projected_lhs: difference ~ reading accept chi2 <= 12 by gaussian_ldlt
compare projected_rhs: reading ~ difference accept chi2 <= 12 by gaussian_ldlt
"#;
    let table_rows: Vec<_> = (0..n)
        .map(|i| serde_json::json!({"label":format!("r{i}"),"values":{"z":i.to_string()}}))
        .collect();
    let axes_bytes = axes.to_string().into_bytes();
    let table = serde_json::json!({"schema_version":"plumb.table/v1","id":"cells","axis_manifest_sha256":sha(&axes_bytes),"columns":["z"],"rows":table_rows});
    let fs = Case::new(src)
        .blob("rows", axes_bytes)
        .blob("cells", table.to_string().into_bytes())
        .run();
    // Each residual has magnitude 2 m; the common mode has eigenvalue 1 + 36n in m².
    let expected = q_rat(4 * n as i128, 1 + 36 * n as i128);
    for name in ["lhs", "rhs"] {
        let f = &fs[name];
        assert_eq!(class(f), "compared", "{name}: {f:?}");
        assert_eq!(
            (measure(f, "chi2.lo"), measure(f, "chi2.hi")),
            (expected.clone(), expected.clone())
        );
    }
    let graph = &fs["graph"];
    assert_eq!(class(graph), "compared", "{graph:?}");
    assert_eq!(measure(graph, "chi2.lo"), q("4/9"));
    assert_eq!(class(&fs["no_floor"]), "unresolved");
    assert_eq!(
        blocked(&fs["singular_vector"]).0,
        RefusalReason::NonPositiveDefiniteCovariance
    );
    assert_eq!(
        class(&fs["restored_floor"]),
        "conflict",
        "{:?}",
        fs["restored_floor"]
    );
    assert_eq!(measure(&fs["restored_floor"], "chi2.lo"), q("100/9"));
    // Subtracting a primitive from itself leaves a zero PSD contribution.
    let projected = q_rat(100 * n as i128, 1 + 9 * n as i128);
    for name in ["projected_lhs", "projected_rhs"] {
        assert_eq!(class(&fs[name]), "compared", "{name}: {:?}", fs[name]);
        assert!(
            measure(&fs[name], "chi2.lo") <= projected
                && projected <= measure(&fs[name], "chi2.hi")
        );
    }
}

#[test]
fn declared_cross_covariance_enters_the_observation_minus_model_contrast() {
    let source = r#"
role d: m
assumption paired: StatisticalModel "Fixed positive cross-covariance."
measurement a: d as km {value 0.002 km noise gaussian(sigma = 0.001 km)}
measurement b: d as m {value 0 m noise gaussian(sigma = 1 m)}
correlated pair: a, b cov 0.75 m^2 assuming paired
compare pass: a ~ b accept chi2 <= 8 by gaussian_ldlt
compare fail: b ~ joint(a) accept chi2 < 8 by gaussian_ldlt
inference twice_a: d as km {value a + a}
inference naive_difference: d as km {value a - b}
theory zero {predict d = 0 m}
compare transported: twice_a ~ b by gaussian_ldlt
compare internal: naive_difference ~ zero by gaussian_ldlt
"#;
    let results = Case::new(source).run();
    for (id, outcome) in [("pass", "compared"), ("fail", "conflict")] {
        assert_eq!(class(&results[id]), outcome);
        assert_eq!(measure(&results[id], "chi2"), q("8"));
        assert!(results[id].assumptions.contains("paired"));
    }
    for id in ["transported", "internal"] {
        assert_eq!(
            blocked(&results[id]).0,
            RefusalReason::UnknownDatasetDependence
        );
    }
    // A negative cross-covariance of -2 would give a positive contrast variance,
    // even though the joint covariance has a negative eigenvalue.
    let invalid = Case::new(&source.replace("0.75 m^2", "-2 m^2")).run();
    assert_eq!(
        blocked(&invalid["pass"]).0,
        RefusalReason::NonPositiveDefiniteCovariance
    );
}

#[test]
fn validated_residual_uses_the_projected_joint_covariance_once() {
    let n = crate::evaluate::linalg::EXACT_LDLT_MAX_N + 1;
    let axis = |id: &str| {
        let items = (0..n)
            .map(|i| {
                serde_json::json!({
                    "id":format!("r{i}"), "role":"reading", "unit":"1", "coordinate":""
                })
            })
            .collect::<Vec<_>>();
        serde_json::to_vec(
            &serde_json::json!({"schema_version":"plumb.axis_manifest/v1","id":id,"items":items}),
        )
        .unwrap()
    };
    let src = r#"
role reading
release survey_a: "First sample"
release survey_b: "Second sample"
artifact ax: Axes from "ax" release survey_a
artifact bx: Axes from "bx" release survey_b
artifact cross: FITS from "cross" axes ax, bx
measurement a: Vector[ax, Dimensionless] {value 2 noise gaussian(sigma=1)}
measurement b: Vector[bx, Dimensionless] {value 0 noise gaussian(sigma=1)}
correlated pair: a, b cov cross
compare direct: a ~ b by gaussian_ldlt
compare reversed: b ~ a by gaussian_ldlt
"#;
    let mut cross = vec![0.; n * n];
    for i in 0..n {
        cross[i * n + i] = 0.5;
    }
    let fs = Case::new(src)
        .blob("ax", axis("a"))
        .blob("bx", axis("b"))
        .blob("cross", fits_image(&[n, n], &cross))
        .run();
    let exact = q_int(4 * n as i128);
    for id in ["direct", "reversed"] {
        assert_eq!(class(&fs[id]), "compared");
        assert!(measure(&fs[id], "chi2.lo") <= exact && exact <= measure(&fs[id], "chi2.hi"));
    }
}
