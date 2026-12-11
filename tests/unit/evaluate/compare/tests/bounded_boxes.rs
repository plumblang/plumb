use super::*;
use plumb::domain::UnresolvedReason;

const SCALAR: &str = r#"
assumption stat.example: StatisticalModel
role probe.scalar
measurement observed: probe.scalar = 0 +- 1 {
  assuming stat.example
  bounded first: abs(delta) <= 1 along 1
  bounded second: abs(delta) <= 1 along 1
}
theory distant {
  predict probe.scalar = 10
}
compare agreement: observed ~ distant
  accept chi2 <= 25
  by bounded_gaussian
"#;

#[test]
fn parallel_systematics_keep_exact_scores_and_names() {
    let finding = |src: &str| Case::new(src).run().remove("agreement").unwrap();
    let f = finding(SCALAR);
    assert_eq!(conflict_kind(&f), ConflictKind::DeclaredBudgetExceeded);
    assert_eq!(
        (measure(&f, "chi2.lo"), measure(&f, "chi2.hi")),
        (q_int(64), q_int(144))
    );

    for (budget, expected) in [
        ("chi2 < 64", "conflict"),
        ("chi2 <= 64", "systematics_limited"),
        ("chi2 <= 144", "compared"),
    ] {
        let f = finding(&SCALAR.replace("chi2 <= 25", budget));
        assert_eq!(class(&f), expected);
        if let Disposition::Evaluated {
            outcome: Outcome::SystematicsLimited { limited_by, .. },
        } = f.disposition
        {
            assert_eq!(limited_by, ["observed.first", "observed.second"]);
        }
    }
    let scaled = SCALAR.replace("second: abs(delta) <= 1 along 1", "second: abs(delta) <= 1/3 along -6\n  bounded null_response: abs(delta) <= 100 along 0\n  bounded zero_width: abs(delta) <= 0 along 10");
    let f = finding(&scaled);
    assert_eq!(
        (measure(&f, "chi2.lo"), measure(&f, "chi2.hi")),
        (q_int(49), q_int(169))
    );
    let f = finding(&SCALAR.replace("0 +- 1", "0 +- 0"));
    assert_eq!(blocked(&f).0, RefusalReason::NonPositiveDefiniteCovariance);

    for width in ["< 1", "<= sqrt(2)"] {
        let inner = SCALAR
            .replace(
                "first: abs(delta) <= 1",
                &format!("first: abs(delta) {width}"),
            )
            .replace("chi2 <= 25", "chi2 <= 100");
        assert_eq!(class(&finding(&inner)), "systematics_limited");
    }
}

#[test]
fn an_outer_enclosure_alone_cannot_establish_systematics_limited() {
    for src in [
        SCALAR.replace("chi2 <= 25", "chi2 <= 80, chi2 >= 100"),
        SCALAR
            .replace("first: abs(delta) <= 1", "first: abs(delta) < 1")
            .replace("chi2 <= 25", "chi2 <= 64"),
        SCALAR
            .replace("abs(delta) <= 1", "abs(delta) <= 1e-70")
            .replace("probe.scalar = 10", "probe.scalar = sqrt(2)")
            .replace("chi2 <= 25", "chi2 <= 2"),
    ] {
        let f = &Case::new(&src).run()["agreement"];
        assert!(
            matches!(
                &f.disposition,
                Disposition::Evaluated {
                    outcome: Outcome::Unresolved {
                        reason: UnresolvedReason::BoundTooLoose,
                        ..
                    }
                }
            ),
            "{f:?}"
        );
    }
}

#[test]
fn singular_joint_systematics_agree_with_a_grid_containing_the_optimum() {
    let mut src = r#"
assumption stat.g: StatisticalModel
bounded common: abs(delta) <= 1
role probe.horizontal
role probe.vertical
measurement horizontal: probe.horizontal = 0 +- 1 {
  assuming stat.g
  bounded local_h: abs(delta) <= 1 along 1
  shared common along 1
}
measurement vertical: probe.vertical = 0 +- 2 {
  assuming stat.g
  bounded local_v: abs(delta) <= 1 along 1
  shared common along 1
}
theory trial {
  x
  y
  predict probe.horizontal = x
  predict probe.vertical = y
}
"#
    .to_owned();
    let points = [
        (0, 0),
        (1, 2),
        (3, 0),
        (-3, 0),
        (0, -3),
        (2, -2),
        (3, -2),
        (-3, 3),
        (4, 3),
    ];
    for (i, (x, y)) in points.iter().enumerate() {
        src += &format!(
            "compare fit{i}: horizontal, vertical ~ trial\n  at x = {x}, y = {y}\n  accept chi2 <= 2\n  by bounded_gaussian\n"
        );
    }
    let findings = Case::new(&src).run();
    for (i, (x, y)) in points.into_iter().enumerate() {
        // At fixed common shift the two optimal local shifts are clipped residuals.
        // The remaining piecewise quadratic has integer breakpoints, and slopes
        // vanish at fifths when both residuals contribute with weights 1 and 1/4.
        let mut lo = i128::MAX;
        let mut hi = 0;
        for common in -5..=5 {
            for h in -5..=5 {
                for v in -5..=5 {
                    let dx: i128 = 5 * x - common - h;
                    let dy: i128 = 5 * y - common - v;
                    let score = 4 * dx * dx + dy * dy;
                    lo = lo.min(score);
                    hi = hi.max(score);
                }
            }
        }
        let f = &findings[&format!("fit{i}")];
        assert_eq!(measure(f, "chi2.lo"), q_rat(lo, 100), "({x},{y})");
        assert_eq!(measure(f, "chi2.hi"), q_rat(hi, 100), "({x},{y})");
        let class_expected = if lo > 200 {
            "conflict"
        } else if hi <= 200 {
            "compared"
        } else {
            "systematics_limited"
        };
        assert_eq!(class(f), class_expected, "({x},{y})");
    }
}

#[test]
fn box_dimension_limit_precedes_enumeration() {
    let src = |n, prediction: &str, budget: &str| {
        let terms = (0..n)
            .map(|i| format!("  bounded drift{i}: abs(delta) <= 1 along 1\n"))
            .collect::<String>();
        SCALAR
            .replace(
                "  bounded first: abs(delta) <= 1 along 1\n  bounded second: abs(delta) <= 1 along 1\n",
                &terms,
            )
            .replace("probe.scalar = 10", prediction)
            .replace("chi2 <= 25", budget)
    };
    let finding = |src: String| Case::new(&src).run().remove("agreement").unwrap();
    // At the limit the ten parallel shifts span a residual of 10 on either side.
    let pass = finding(src(MAX_BOX_DIMENSIONS, "probe.scalar = 10", "chi2 <= 400"));
    assert_eq!(class(&pass), "compared");
    assert_eq!(
        (measure(&pass, "chi2.lo"), measure(&pass, "chi2.hi")),
        (q_int(0), q_int(400))
    );
    let conflict = finding(src(MAX_BOX_DIMENSIONS, "probe.scalar = 30", "chi2 <= 25"));
    assert_eq!(
        conflict_kind(&conflict),
        ConflictKind::DeclaredBudgetExceeded
    );
    assert_eq!(measure(&conflict, "chi2.lo"), q_int(400));

    let over = finding(src(
        MAX_BOX_DIMENSIONS + 1,
        "probe.scalar = 10",
        "chi2 <= 400",
    ));
    assert!(
        work_limit(&over).contains(&format!(
            "{} exceeds max_box_dimensions {MAX_BOX_DIMENSIONS}",
            MAX_BOX_DIMENSIONS + 1
        )),
        "{over:?}"
    );
    assert!(!over.measures.contains_key("chi2.lo"));
}

// p fits the first row; every bounded systematic shifts both rows, so the second row's residual
// spans its value plus or minus the number of systematics.
const FIT: &str = r#"
role phot.magnitude: mag
artifact rows_axis: Axes from "rows.json"
artifact parameters: Axes from "params.json"
artifact design: CSV layout matrix from "design.csv" axes parameters, rows_axis
measurement magnitudes: Vector[rows_axis, mag] {
  value 0 mag
BOUNDED  noise gaussian(sigma = 1 mag)
}
fit offset: magnitudes ~ linear(design) as q
  accept chi2 <= 400
  by validated_gls
"#;

fn fit(n: usize, value: &str, budget: &str) -> Finding {
    let axis = |ids: &[&str]| {
        serde_json::to_vec(&serde_json::json!({
            "schema_version": "plumb.axis_manifest/v1",
            "id": "manifest",
            "items": ids.iter().map(|id| serde_json::json!({
                "id": id, "role": "phot.magnitude", "unit": "mag", "coordinate": ""
            })).collect::<Vec<_>>()
        }))
        .unwrap()
    };
    let terms = (0..n)
        .map(|i| format!("  bounded drift{i}: abs(delta) <= 1 mag along 1\n"))
        .collect::<String>();
    let src = FIT
        .replace("BOUNDED", &terms)
        .replace("value 0 mag", value)
        .replace("chi2 <= 400", budget);
    Case::new(&src)
        .blob("rows.json", axis(&["a", "b"]))
        .blob("params.json", axis(&["p"]))
        .blob("design.csv", b"1,0\n".to_vec())
        .run_fits()
        .remove("offset")
        .unwrap()
}

#[test]
fn fit_box_dimension_limit_reports_work_limit() {
    assert_eq!(
        class(&fit(MAX_BOX_DIMENSIONS, "value 0 mag", "chi2 <= 400")),
        "compared"
    );
    let conflict = fit(MAX_BOX_DIMENSIONS, "value 30 mag", "chi2 <= 25");
    assert_eq!(class(&conflict), "conflict");
    assert!(
        measure(&conflict, "chi2_min.lo") >= q_int(399),
        "{conflict:?}"
    );
    let over = fit(MAX_BOX_DIMENSIONS + 1, "value 0 mag", "chi2 <= 400");
    assert!(
        work_limit(&over).contains(&format!(
            "{} exceeds max_box_dimensions {MAX_BOX_DIMENSIONS}",
            MAX_BOX_DIMENSIONS + 1
        )),
        "{over:?}"
    );
}

#[test]
fn profiling_a_free_row_preserves_the_parallel_bounds_on_the_other() {
    let src = SCALAR
        .replace(
            "theory distant",
            r#"
measurement other: probe.scalar = 50 +- 1 {
  assuming stat.example
  bounded free_shift: abs(delta) <= inf along 1
  bounded finite_shift: abs(delta) <= 1 along 1
}
theory distant"#,
        )
        .replace("agreement: observed ~", "agreement: observed, other ~");
    let f = &Case::new(&src).run()["agreement"];
    assert_eq!(conflict_kind(f), ConflictKind::DeclaredBudgetExceeded);
    assert_eq!(measure(f, "chi2_profiled.lo"), q_int(64));
    let f = &Case::new(&src.replace("chi2 <= 25", "chi2 <= 64")).run()["agreement"];
    assert_eq!(class(f), "non_identifiable");
    assert!(matches!(&f.disposition, Disposition::Evaluated {
        outcome: Outcome::NonIdentifiable {
            direction: plumb::domain::Degeneracy::UnboundedSystematics(ids), ..
        }
    } if ids == &["other.free_shift"]));
}

#[test]
fn guarded_rule_preserves_bounded_extrema_and_withholds_invalid_scores() {
    let guarded = SCALAR.replace(
        "theory distant {\n  predict probe.scalar = 10\n}",
        "role probe.input\ntheory distant { predict probe.input = 10 }\nrule transfer: (probe.input) -> probe.scalar valid when input > 0 = input",
    );
    let findings = Case::new(&guarded).run();
    let f = &findings["agreement"];
    assert_eq!(conflict_kind(f), ConflictKind::DeclaredBudgetExceeded);
    assert_eq!(
        (measure(f, "chi2.lo"), measure(f, "chi2.hi")),
        (q_int(64), q_int(144))
    );
    let outside = Case::new(&guarded.replace("probe.input = 10", "probe.input = -10")).run();
    let rejected = &outside["agreement"];
    assert_eq!(
        blocked(rejected),
        (RefusalReason::DomainViolation, Some("transfer".into()))
    );
    assert_eq!(rejected.active_biases, f.active_biases);
    assert_eq!(rejected.bridge_id, f.bridge_id);
    assert!(!rejected.measures.keys().any(|k| k.starts_with("chi2")));
}
