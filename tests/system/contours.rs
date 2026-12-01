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
                f.measures["predicted.lo"],
                yields.iter().min().unwrap().to_string()
            );
            assert_eq!(
                f.measures["predicted.hi"],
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
        opposite.measures["excess.lo"],
        gaps.iter().min().unwrap().to_string()
    );
    assert_eq!(
        opposite.measures["excess.hi"],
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
compare test_{name}: lee_2020_yukawa_range ~ {name} by exclusion_contour"
        )
        .unwrap();
    }
    let fs = findings(&source);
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
    assert_eq!(fs["test_closed_edge"].measures["excess.lo"], "0");
    assert_eq!(fs["test_closed_edge"].measures["excess.hi"], "2");
    assert_eq!(fs["test_open_pass"].measures["confidence"], "19/20");
}
