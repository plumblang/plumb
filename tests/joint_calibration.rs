use plumb::check::Report;
use plumb::domain::{Disposition, EmpiricalResult, RefusalReason};
use plumb::runner::{AuditSelection, RunOptions, lock_dir, modules::CheckCache, run_audit_in};
use std::fs;

fn audit(study: &str, point: Option<(&str, bool)>) -> Report {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("candidate.plumb");
    let values = dir.path().join("point.json");
    fs::write(&entry, "import referee (atlas as proposal)").unwrap();
    fs::write(dir.path().join("referee.plumb"), study).unwrap();
    if let Some((alpha, _)) = point {
        fs::write(&values, format!(r#"{{"alpha":"{alpha}"}}"#)).unwrap();
    }
    lock_dir(dir.path()).unwrap();
    run_audit_in(
        &entry,
        AuditSelection {
            theory: Some("proposal"),
            scope: Some("frozen"),
            witness: point.filter(|(_, fix)| !fix).map(|_| values.as_path()),
        },
        RunOptions {
            fix: point.filter(|(_, fix)| *fix).map(|_| values.as_path()),
            cache: false,
            ..Default::default()
        },
        &mut CheckCache::in_memory(),
    )
    .unwrap()
    .report
}

fn circular(report: &Report, gate: &str) {
    let finding = &report.findings[gate];
    assert!(
        matches!(
            finding.disposition,
            Disposition::Blocked {
                reason: RefusalReason::CircularCalibration,
                ..
            }
        ),
        "{finding:?}"
    );
    assert!(finding.observed.len() >= 2);
    assert!(
        !finding
            .measures
            .keys()
            .any(|k| k.starts_with("witness.") || k.starts_with("chi2"))
    );
    let summary = report.audit_summary.as_ref().unwrap();
    assert_eq!(summary.empirical, EmpiricalResult::Undetermined);
    assert!(summary.tested_domain.witness_obligation.is_none());
}

const DATA: &str = r#"
role blue
role red
role other
def center = 6
def independent = 6
measurement tight: blue = center +- 1
measurement loose: red = 0 +- 1
measurement third: other = independent +- 1
assumption stat.hold: statistical "Hold a reported centre fixed."
def held = center fixed from tight assuming stat.hold
def clean = independent fixed from third assuming stat.hold
"#;

#[test]
fn a_control_and_candidate_cannot_test_each_others_calibration() {
    let template = r#"
def relay() = INPUT
theory family { param alpha in [-10,10] }
theory atlas extends family { predict blue = alpha predict red = (relay() - alpha)/20 }
theory polar extends atlas {}
compare sky: LEFT ~ atlas accept chi2 <= 1 by consistency_graph
compare cal: RIGHT ~ polar accept chi2 <= 1 by consistency_graph
scope frozen { check sky LINK check cal }
"#;
    for (a, b) in [("loose", "tight"), ("tight", "loose")] {
        for (link, gate) in [
            ("", "frozen::global_joint"),
            (
                "share witness with companion } scope companion {",
                "frozen::shared_witness",
            ),
        ] {
            let study = format!("{DATA}{template}")
                .replace("LEFT", a)
                .replace("RIGHT", b)
                .replace("LINK", link);
            for mode in [Some(("0", false)), Some(("6", true))] {
                circular(&audit(&study.replace("INPUT", "held"), mode), gate);
                let good = audit(&study.replace("INPUT", "clean"), mode);
                assert_eq!(
                    good.audit_summary.unwrap().empirical,
                    EmpiricalResult::Agreement
                );
            }
        }
    }
}

#[test]
fn a_required_control_cannot_lend_its_measured_centre_to_a_partition() {
    let template = r#"
role green
measurement close: green = 6 +- 1
theory atlas { param x in [-10,10] predict red = x predict green = x + INPUT - 6 predict blue = 6 }
theory polar extends atlas {}
compare cal: tight ~ polar accept chi2 <= 1 by consistency_graph
scope frozen { check left: loose accept chi2 <= 100 check right: close accept chi2 <= 100 check cal accept q_dmap <= LIMIT }
"#;
    for (limit, outcome) in [
        ("10", EmpiricalResult::Conflict),
        ("18", EmpiricalResult::Agreement),
    ] {
        let study = format!("{DATA}{template}").replace("LIMIT", limit);
        let bad = audit(&study.replace("INPUT", "held"), None);
        circular(&bad, "frozen::global_joint");
        assert!(
            !bad.findings["frozen::q_dmap"]
                .measures
                .contains_key("q_dmap")
        );
        let good = audit(&study.replace("INPUT", "clean"), None);
        assert_eq!(good.audit_summary.unwrap().empirical, outcome);
        assert_eq!(
            good.findings["frozen::q_dmap"].measures["q_dmap"]
                .as_interval()
                .unwrap()
                .lo,
            "18"
        );
    }
}

#[test]
fn projections_must_be_independent_of_each_others_held_sources() {
    let template = r#"
role green
assumption stat.published: statistical
inference endpt: green { noise published_interval(lower = 1, upper = 3, level = 0.9) assuming stat.published }
theory atlas { param alpha in [-10,10] predict green = (INPUT - 6) + alpha predict blue = alpha }
compare sky: endpt ~ atlas by exclusion_contour
scope frozen { check sky LINK check dawn: tight accept chi2 <= 1 }
"#;
    for (link, gate) in [
        ("", "frozen::global_joint"),
        (
            "share witness with companion } scope companion {",
            "frozen::shared_witness",
        ),
    ] {
        let study = format!("{DATA}{template}").replace("LINK", link);
        circular(&audit(&study.replace("INPUT", "held"), None), gate);
        let good = audit(&study.replace("INPUT", "clean"), None);
        assert_eq!(
            good.audit_summary.unwrap().empirical,
            EmpiricalResult::Conflict
        );
        assert_eq!(
            good.findings[gate].measures["joint.disjoint_parameter"],
            "alpha"
        );
    }
}

#[test]
fn linked_scopes_cannot_restore_a_partition_using_a_required_measurement() {
    let study = r#"
role green
measurement close: green = 6 +- 1
theory atlas {
  param alpha in [-10,10]
  predict red = alpha
  predict green = alpha + SOURCE - 6
  predict blue = CONTROL
}
theory polar extends atlas {}
compare cal: tight ~ polar accept chi2 <= 1 by consistency_graph
scope frozen {
  check left: loose accept chi2 <= 100
  check right: close accept chi2 <= 100
  accept q_dmap <= LIMIT
  share witness with companion
}
scope companion { check cal }
"#;
    let data = DATA.replace(
        "measurement loose: red = 0 +- 1",
        "def zero = 0
measurement loose: red = zero +- 1
def other_direction = zero fixed from loose assuming stat.hold",
    );
    for (limit, outcome) in [
        ("10", EmpiricalResult::Conflict),
        ("18", EmpiricalResult::Agreement),
    ] {
        let cases = format!("{data}{study}").replace("LIMIT", limit);
        let direct = cases
            .replace("check cal }", "check plain: tight accept chi2 <= 1 }")
            .replace("SOURCE", "held")
            .replace("CONTROL", "6");
        let bad = audit(&direct, None);
        circular(&bad, "frozen::shared_witness");
        circular(&bad, "frozen::global_joint");
        assert_eq!(
            bad.findings["frozen::q_dmap"].measures["q_dmap.result"],
            "unresolved"
        );
        for (input, control) in [("held", "6"), ("6", "6 + other_direction")] {
            let bad = audit(
                &cases.replace("SOURCE", input).replace("CONTROL", control),
                None,
            );
            circular(&bad, "frozen::shared_witness");
            circular(&bad, "frozen::global_joint");
            let score = &bad.findings["frozen::q_dmap"];
            assert!(!score.measures.contains_key("q_dmap"));
            assert_eq!(score.measures["q_dmap.result"], "unresolved");
        }
        let good = audit(
            &cases.replace("SOURCE", "clean").replace("CONTROL", "6"),
            None,
        );
        assert_eq!(good.audit_summary.unwrap().empirical, outcome);
        assert_eq!(
            good.findings["frozen::q_dmap"].measures["q_dmap"]
                .as_interval()
                .unwrap()
                .lo,
            "18"
        );
    }
}

#[test]
fn an_unrelated_linked_calibration_cannot_hide_a_certified_partition_conflict() {
    let study = format!(
        "{DATA}{}",
        r#"
role green
role violet
measurement close: green = 6 +- 1
measurement target: violet = 6 +- 1
theory atlas {
  param alpha in [-10,10]
  predict red = alpha
  predict green = alpha
  predict violet = held
  predict blue = 6
}
theory polar extends atlas {}
compare cal: tight ~ polar accept chi2 <= 1 by consistency_graph
scope frozen {
  check left: loose accept chi2 <= 100
  check right: close accept chi2 <= 100
  accept q_dmap <= 10
  share witness with companion
}
scope companion { check sky: target accept chi2 <= 1 check cal }
"#
    );
    let report = audit(&study, None);
    assert_eq!(
        report.audit_summary.unwrap().empirical,
        EmpiricalResult::Conflict
    );
    assert_eq!(
        report.findings["frozen::q_dmap"].measures["q_dmap.result"],
        "conflict"
    );
    assert!(matches!(
        report.findings["frozen::shared_witness"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::CircularCalibration,
            ..
        }
    ));
}
