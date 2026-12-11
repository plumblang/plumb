use crate::support::fixtures::repo_root;
use plumb::domain::{Disposition, Outcome, RefusalReason};
use plumb::runner::load_receipt;
use std::fmt::Write;
use std::process::Command;
use tempfile::tempdir;

fn findings(source: &str) -> std::collections::BTreeMap<String, plumb::domain::Finding> {
    let dir = tempdir().unwrap();
    let path = dir.path().join("probe.plumb");
    let out = dir.path().join("result");
    std::fs::write(&path, source).unwrap();
    let result = Command::new(env!("CARGO_BIN_EXE_plumb"))
        .arg("check")
        .arg(&path)
        .arg("--out")
        .arg(&out)
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    load_receipt(&out.join("receipt.json"))
        .unwrap()
        .body
        .findings
}

#[test]
fn conus_upper_endpoint_includes_equality_and_tests_the_whole_band() {
    let root = repo_root();
    let mut src =
        std::fs::read_to_string(root.join("examples/nuclear/coherent_limit.plumb")).unwrap();
    let points = [1, 80, 82, 84, 85, 87, 88, 89];
    for center in points {
        writeln!(
            src,
            "
prediction band{center}: conus.runs_1_2_signal_events {{
  value {center}
  bounded normalization: abs(delta) <= 3 along 1
  derived from benchmark.contour_probe
}}
compare trial{center}: conus_2021_signal_upper_limit ~ band{center}
  assuming regime.conus_2021_signal_template
  by exclusion_contour"
        )
        .unwrap();
    }
    let fs = findings(&src);
    assert_eq!(fs["reference_signal"].disposition.class_key(), "compared");
    assert_eq!(fs["reference_signal"].measures["confidence"], "9/10");
    assert_eq!(
        fs["eightfold_reference_signal"].disposition.class_key(),
        "conflict"
    );
    for center in points {
        let f = &fs[&format!("trial{center}")];
        // The extrema are integers for this scalar affine shift, so enumeration
        // includes both endpoints and independently checks the inclusive threshold.
        let yields: Vec<i32> = (-3..=3).map(|offset| center + offset).collect();
        let expected = if yields.iter().any(|n| *n < 0) {
            "blocked"
        } else if yields.iter().all(|n| *n <= 85) {
            "compared"
        } else if yields.iter().all(|n| *n > 85) {
            "conflict"
        } else {
            "systematics_limited"
        };
        assert_eq!(f.disposition.class_key(), expected, "{f:?}");
        assert!(
            f.active_biases
                .contains(&format!("band{center}.normalization"))
        );
        if expected == "blocked" {
            assert!(matches!(
                f.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::DomainViolation,
                    ..
                }
            ));
        } else {
            assert_eq!(
                f.measures["predicted"].as_interval().unwrap().lo,
                yields.iter().min().unwrap().to_string()
            );
            assert_eq!(
                f.measures["predicted"].as_interval().unwrap().hi,
                yields.iter().max().unwrap().to_string()
            );
            assert_eq!(f.measures["limit"], "85");
        }
    }
}

#[test]
fn contour_biases_pool_in_common_units_and_unpublished_tests_refuse() {
    let src = r#"
role probe.range: um
bounded calibration: abs(delta) <= 2 um
measurement edge: probe.range as um {
  value 10 um
  noise published_limit(confidence = 0.95)
  shared calibration along 1
}
prediction model: probe.range as m {
  value 0.000010 m
  shared calibration along 1
  derived from benchmark.range
}
prediction opposing: probe.range as m {
  value 0.000010 m
  shared calibration along -1
  derived from benchmark.range
}
prediction noisy: probe.range as um {
  value 9 um
  noise gaussian(sigma = 1 um)
  derived from benchmark.range
}
measurement ordinary: probe.range = 10 +- 2 um
measurement bad_confidence: probe.range {
  value 10 um
  noise published_limit(confidence = 2)
}
compare same: edge ~ model by exclusion_contour
compare opposite: edge ~ opposing by exclusion_contour
compare unsupported: edge ~ noisy by exclusion_contour
compare no_limit: ordinary ~ model by exclusion_contour
compare bad_level: bad_confidence ~ model by exclusion_contour
"#;
    let fs = findings(src);
    assert_eq!(fs["same"].disposition.class_key(), "compared");
    assert_eq!(fs["same"].measures["excess"], "0");
    assert_eq!(fs["same"].measures["confidence"], "19/20");
    let opposite = &fs["opposite"];
    let Disposition::Evaluated {
        outcome: Outcome::SystematicsLimited { limited_by, .. },
    } = &opposite.disposition
    else {
        panic!("{opposite:?}")
    };
    assert_eq!(limited_by, &["calibration"]);
    let gaps: Vec<_> = (-2..=2).map(|d| (10 - d) - (10 + d)).collect();
    assert_eq!(
        opposite.measures["excess"].as_interval().unwrap().lo,
        gaps.iter().min().unwrap().to_string()
    );
    assert_eq!(
        opposite.measures["excess"].as_interval().unwrap().hi,
        gaps.iter().max().unwrap().to_string()
    );
    for (id, expected) in [
        ("unsupported", RefusalReason::UnconsumedBias),
        ("no_limit", RefusalReason::IncompatibleConditioning),
        ("bad_level", RefusalReason::DomainViolation),
    ] {
        assert!(
            matches!(&fs[id].disposition, Disposition::Blocked { reason, .. } if *reason == expected),
            "{:?}",
            fs[id]
        );
    }
}

#[test]
fn torsion_balance_strict_edges_and_uncertified_numerical_overlap() {
    let mut source =
        std::fs::read_to_string(repo_root().join("examples/gravity/static_support.plumb")).unwrap();
    for (name, center, bound) in [
        ("closed_edge", "39.6 um", "<= 1 um"),
        ("open_edge", "39.6 um", "< 1 um"),
        ("open_pass", "37.6 um", "< 1 um"),
        ("just_inside", "(39.6 - 1e-30) * 1 um", "< 1 um"),
        ("inner_crossing", "38.6 um", "< 1 um"),
        (
            "numerical",
            "(38.6 + sqrt(2) * sqrt(2) - 2) * 1 um",
            "<= 1e-80 um",
        ),
        ("unbounded", "38.6 um", "<= inf"),
    ] {
        writeln!(
            source,
            "
prediction {name}: gravity.yukawa_range_limit_unit_strength {{
  value {center}
  bounded range_shift: abs(delta) {bound} along 1
  derived from benchmark.upper_limit_probe
}}
compare test_{name}: lee_2020_yukawa_range ~ {name}
  assuming ontology.newtonian_plus_yukawa, calibration.lee_2020_platinum_torque, regime.lee_unscreened_yukawa
  by exclusion_contour"
        )
        .unwrap();
    }
    // A caller's separation cannot remove the published unit-strength limit.
    source.push_str(
        "\ncompare different_separation: lee_2020_yukawa_range ~ unit_strength_yukawa
  at interaction_range = 45 um, separation = 41 um
  by exclusion_contour\n",
    );
    let fs = findings(&source);
    assert_eq!(
        fs["different_separation"].disposition,
        fs["long_range_yukawa"].disposition
    );
    for (name, class) in [
        ("closed_edge", "systematics_limited"),
        ("open_edge", "conflict"),
        ("open_pass", "compared"),
        ("just_inside", "systematics_limited"),
        ("inner_crossing", "systematics_limited"),
        ("numerical", "unresolved"),
        ("unbounded", "blocked"),
    ] {
        let f = &fs[&format!("test_{name}")];
        assert_eq!(f.disposition.class_key(), class, "{f:?}");
    }
    assert_eq!(
        fs["test_closed_edge"].measures["excess"]
            .as_interval()
            .unwrap()
            .lo,
        "0"
    );
    assert_eq!(
        fs["test_closed_edge"].measures["excess"]
            .as_interval()
            .unwrap()
            .hi,
        "2"
    );
    assert_eq!(fs["test_open_pass"].measures["confidence"], "19/20");
}

#[test]
fn published_interval_checks_both_edges_and_canonical_shifts() {
    let src = r#"
role distance: um
assumption stat.interval: StatisticalModel "Closed 90% confidence interval from the published fit."
bounded cal: abs(delta) <= 1 um
bounded origin: abs(delta) <= inf
inference band: distance {
  value 7 um
  noise published_interval(lower = 6 um, upper = 9 um, level = 0.9) assuming stat.interval
}
inference shifted: distance {
  shared cal along 1
  noise published_interval(lower = 6 um, upper = 9 um, level = 0.9) assuming stat.interval
}
inference relative_band: distance {
  shared origin along 1
  noise published_interval(lower = 6 um, upper = 9 um, level = 0.9) assuming stat.interval
}
theory fixed { param x: um predict distance = x }
prediction spans_both: distance { value 7 um bounded offset: abs(delta) <= 4 um along 1 derived from benchmark.geometry }
prediction touches: distance { value 5 um bounded offset: abs(delta) <= 1 um along 1 derived from benchmark.geometry }
prediction strict_below: distance { value 5 um bounded offset: abs(delta) < 1 um along 1 derived from benchmark.geometry }
prediction strict_above: distance { value 10 um bounded offset: abs(delta) < 1 um along 1 derived from benchmark.geometry }
prediction same: distance as m { value 0.000006 m shared cal along 1 derived from benchmark.geometry }
prediction relative: distance { value 6 um shared origin along 1 derived from benchmark.geometry }
compare lower_edge: band ~ fixed at x = 0.000006 m by exclusion_contour
compare upper_edge: band ~ fixed at x = 9 um by exclusion_contour
compare below: band ~ fixed at x = (6 - 1e-30) * 1 um by exclusion_contour
compare above: band ~ fixed at x = (9 + 1e-30) * 1 um by exclusion_contour
compare spans: band ~ spans_both by exclusion_contour
compare touches_lower: band ~ touches by exclusion_contour
compare open_below: band ~ strict_below by exclusion_contour
compare open_above: band ~ strict_above by exclusion_contour
compare cancels: shifted ~ same by exclusion_contour
compare common_origin: relative_band ~ relative by exclusion_contour
compare numerical_edge: band ~ fixed at x = (6 + sqrt(2) * sqrt(2) - 2) * 1 um by exclusion_contour
"#;
    let fs = findings(src);
    for (id, class) in [
        ("lower_edge", "compared"),
        ("upper_edge", "compared"),
        ("below", "conflict"),
        ("above", "conflict"),
        ("open_below", "conflict"),
        ("open_above", "conflict"),
        ("spans", "systematics_limited"),
        ("touches_lower", "systematics_limited"),
        ("cancels", "compared"),
        ("common_origin", "compared"),
        ("numerical_edge", "unresolved"),
    ] {
        assert_eq!(fs[id].disposition.class_key(), class, "{id}: {:?}", fs[id]);
        assert!(fs[id].assumptions.contains("stat.interval"));
        assert_eq!(fs[id].measures["interval.level"], "9/10");
        assert!(!fs[id].measures.contains_key("chi2"));
    }
    assert_eq!(fs["common_origin"].measures["relative_prediction"], "6");
    assert!(!fs["common_origin"].measures.contains_key("predicted"));
}

#[test]
fn published_interval_refuses_invalid_constructions_and_likelihood_reuse() {
    let mut src = String::from(
        r#"
role signal: Dimensionless
assumption stat.set: StatisticalModel
assumption regime.fit: RegimeApproximation
theory exact_model { predict signal = 2 }
measurement readout: signal = 2 +- 1
measurement bare: signal { value 2 }
inference set_only: signal { noise published_interval(lower = 1, upper = 4, level = 0.9) assuming stat.set }
inference captured: signal { value set_only }
inference guarded: signal {
  noise published_interval(lower = 1, upper = 4, level = 0.9) assuming stat.set
  conditioned on extraction requires regime.fit valid when fiducial > 0
}
compare lacks_centre: guarded ~ exact_model assuming regime.fit by exclusion_contour
inference narrower: signal {
  noise published_interval(lower = 1, upper = 3, level = 0.6) assuming stat.set
  conditioned on second_extraction requires regime.fit valid when predicted > 1
}
inference wider: signal {
  noise published_interval(lower = 0, upper = 4, level = 0.95) assuming stat.set
  conditioned on second_extraction requires regime.fit valid when predicted > 1
}
compare single_band: narrower ~ exact_model assuming regime.fit expect compared by exclusion_contour
compare unknown_model: set_only ~ bare by exclusion_contour
compare noisy_model: set_only ~ readout by exclusion_contour
compare wrong_checker: set_only ~ exact_model by gaussian_ldlt
compare reverse: readout ~ set_only by gaussian_ldlt
compare stacked: readout ~ captured by gaussian_ldlt
compare extra_judge: set_only ~ exact_model accept 0 > 1 by exclusion_contour
"#,
    );
    for (id, args, premise, central, reason) in [
        (
            "reversed",
            "lower = 3, upper = 2, level = 0.9",
            "stat.set",
            "",
            "domain_violation",
        ),
        (
            "degenerate",
            "lower = 2, upper = 2, level = 0.9",
            "stat.set",
            "",
            "domain_violation",
        ),
        (
            "zero_level",
            "lower = 1, upper = 3, level = 0",
            "stat.set",
            "",
            "domain_violation",
        ),
        (
            "one_level",
            "lower = 1, upper = 3, level = 1",
            "stat.set",
            "",
            "domain_violation",
        ),
        (
            "missing_premise",
            "lower = 1, upper = 3, level = 0.9",
            "regime.fit",
            "",
            "missing_assumption",
        ),
        (
            "duplicate",
            "lower = 1, lower = 2, level = 0.9",
            "stat.set",
            "",
            "domain_violation",
        ),
        (
            "inexact",
            "lower = sqrt(2), upper = 3, level = 0.9",
            "stat.set",
            "",
            "domain_violation",
        ),
        (
            "outside_centre",
            "lower = 1, upper = 3, level = 0.9",
            "stat.set",
            "value 4",
            "domain_violation",
        ),
    ] {
        writeln!(src, "inference {id}: signal {{ {central} noise published_interval({args}) assuming {premise} }}\ncompare test_{id}: {id} ~ exact_model expect blocked {reason} from {id} by exclusion_contour").unwrap();
    }
    let fs = findings(&src);
    for (id, expected) in [
        ("unknown_model", RefusalReason::UnspecifiedUncertainty),
        ("noisy_model", RefusalReason::UnconsumedBias),
        ("extra_judge", RefusalReason::IncompatibleConditioning),
        ("wrong_checker", RefusalReason::IncompatibleConditioning),
        ("reverse", RefusalReason::IncompatibleConditioning),
        ("stacked", RefusalReason::IncompatibleConditioning),
        ("lacks_centre", RefusalReason::DomainViolation),
    ] {
        assert!(
            matches!(&fs[id].disposition, Disposition::Blocked{reason,..} if *reason == expected),
            "{id}: {:?}",
            fs[id]
        );
    }
}

#[test]
fn published_interval_endpoints_have_observable_units_and_level_is_dimensionless() {
    use crate::support::Case;
    use plumb::syntax::diag::Code;
    let src = "role length: m\nassumption stat.source: StatisticalModel\nmeasurement band: length { noise published_interval(lower = 1 m, upper = 3 m, level = 0.9) assuming stat.source }";
    for (valid, invalid) in [
        ("lower = 1 m", "lower = 1 s"),
        ("upper = 3 m", "upper = 3"),
        ("level = 0.9", "level = 0.9 kg"),
    ] {
        Case::inline("band.plumb", &src.replace(valid, invalid))
            .check_expecting_diagnostics()
            .assert_code(Code::DimensionMismatch);
    }
}

#[test]
fn equal_endpoints_with_different_statistical_constructions_refuse_receipt_comparison() {
    use plumb::domain::ComparisonVerdict;
    let dir = tempdir().unwrap();
    let path = dir.path().join("band.plumb");
    let run = |construction: &str| {
        let src = format!(
            "role rate: Dimensionless\nassumption stat.set: StatisticalModel \"{construction}\"\ninference band: rate {{ noise published_interval(lower = 1, upper = 2, level = 0.9) assuming stat.set }}\ntheory fixed {{ predict rate = 1.5 }}\ncompare test: band ~ fixed by exclusion_contour"
        );
        std::fs::write(&path, src).unwrap();
        plumb::runner::run_check(
            &path,
            plumb::runner::RunOptions {
                std_root: plumb::runner::default_std_root().as_deref(),
                ..Default::default()
            },
        )
        .unwrap()
        .receipt
    };
    let confidence = run("Central confidence interval from the sampling model.");
    let credible = run("Equal-tail posterior interval under a uniform prior.");
    assert!(matches!(
        plumb::evaluate::compare_receipts(&confidence, &credible).as_slice(),
        [ComparisonVerdict::Refused {
            reason: RefusalReason::IncompatibleConditioning,
            ..
        }]
    ));
}
