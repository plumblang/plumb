use crate::support::{Rat, fixtures::repo_root};
use plumb::check::{MemoryStore, Report, audit_with_modules};
use plumb::domain::{
    AdmissionStatus, AuditStatus, Disposition, DomainKind, EmpiricalResult, Finding, LimitMetric,
    RefusalReason, ScopeCoverage, StudyLimit, SurplusStatus,
};
use plumb::runner::{AuditSelection, RunOptions, lock_dir};
use plumb::syntax::diag::Severity;
use plumb::syntax::span::{FileId, SourceFile};
use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};
use tempfile::{TempDir, tempdir};

const LIBRARY: &str = r#"
role particle.delta : Dimensionless
role cosmo.ruler : Dimensionless
assumption calibration.reviewed : regime
measurement near : particle.delta {
  value 0
  noise gaussian(sigma = 1)
}
inference far : cosmo.ruler {
  value 0
  noise gaussian(sigma = 0.25)
  conditioned on standard requires calibration.reviewed
}
rule propagate : (particle.delta) -> cosmo.ruler
  grants calibration.reviewed
  = delta
claim identity : 1 == 1
  by exact_rational
scope frozen {
  check local: near accept chi2 <= 4
  check distant: far accept far.chi2 <= 1 after identity
  check identity
  open unknown "No catalogue entry"
}
"#;
const CANDIDATE: &str = r#"
assumption regime.cand.new : regime
theory proposal {
  param x : Dimensionless in [-10, 10]
  assume regime.cand.new
  predict particle.delta = x
    assuming calibration.reviewed
}
"#;

struct Fixture {
    dir: TempDir,
    target: PathBuf,
    std: PathBuf,
}

impl Fixture {
    fn new(library: &str, candidate: &str) -> Self {
        Self::with_files(library, candidate, &[])
    }

    fn with_files(library: &str, candidate: &str, files: &[(&str, &str)]) -> Self {
        let dir = tempdir().unwrap();
        let std = dir.path().join("std");
        fs::create_dir(&std).unwrap();
        fs::write(std.join("referee.plumb"), library).unwrap();
        for (name, contents) in files {
            fs::write(std.join(name), contents).unwrap();
        }
        lock_dir(&std).unwrap();
        let target = dir.path().join("proposal.plumb");
        fs::write(&target, candidate).unwrap();
        Self { dir, target, std }
    }

    fn audit(&self, args: &[&str]) -> Output {
        Command::new(env!("CARGO_BIN_EXE_plumb"))
            .arg("audit")
            .arg(&self.target)
            .args(["--theory", "proposal", "--scope", "frozen", "--std"])
            .arg(&self.std)
            .args(args)
            .output()
            .unwrap()
    }

    fn report(&self, args: &[&str]) -> Report {
        let mut args = args.to_vec();
        args.push("--json");
        let out = self.audit(&args);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        serde_json::from_slice(&out.stdout).unwrap()
    }

    fn refuses(&self, args: &[&str], message: &str) {
        let out = self.audit(args);
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(message),
            "{out:?}"
        );
    }
}

fn audit_mem_raw(library: &str, candidate: &str) -> Report {
    audit_with_modules(
        &[SourceFile::new("proposal.plumb", candidate)],
        &BTreeMap::from([(
            "std.referee".into(),
            SourceFile::with_id(FileId(1), "referee.plumb", library),
        )]),
        &MemoryStore::default(),
        "proposal",
        "frozen",
        None,
    )
}

fn audit_mem(library: &str, candidate: &str) -> Report {
    let report = audit_mem_raw(library, candidate);
    assert!(
        !report
            .diagnostics
            .iter()
            .any(|d| d.severity == Severity::Error),
        "{:#?}",
        report.diagnostics
    );
    report
}

fn refuses_mem(library: &str, candidate: &str, message: &str) {
    let report = audit_mem_raw(library, candidate);
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.severity == Severity::Error),
        "expected error diagnostic containing `{message}`, got {:#?}",
        report.diagnostics
    );
    assert!(
        report.diagnostics.iter().any(|d| {
            d.code.as_str().contains(message)
                || d.message.contains(message)
                || d.help.iter().any(|h| h.contains(message))
        }),
        "expected diagnostic mentioning `{message}`, got {:#?}",
        report.diagnostics
    );
}

fn reason(finding: &Finding) -> RefusalReason {
    match &finding.disposition {
        Disposition::Blocked { reason, .. } => *reason,
        other => panic!("expected blocked, got {other:?}"),
    }
}

const FORCE_READINGS: &str = r#"
role force.small: N
role force.large: N
measurement low: force.small = 18 +- 1 N
measurement high: force.large = 37 +- 1 N
scope frozen {
  check small: low accept chi2 <= 4
  check large: high accept chi2 <= 4
}"#;
const FORCE_MODEL: &str = r#"
theory proposal {
  param g in [1,8]
  predict force.small = g * 4 N
  predict force.large = g * 7 N
}"#;

#[test]
fn terminal_audit_distinguishes_the_common_point_from_separate_checks() {
    let fixture = Fixture::new(FORCE_READINGS, FORCE_MODEL);
    let dir = fixture.dir.path().join("results");
    let run = fixture.audit(&["--out", dir.to_str().unwrap()]);
    assert!(run.status.success(), "{run:?}");
    let terminal = String::from_utf8(run.stdout).unwrap();
    let receipt = plumb::runner::load_receipt(&dir.join("receipt.json")).unwrap();
    let findings = &receipt.body.findings;
    let joint = &findings["frozen::global_joint"].measures;
    assert_eq!(joint["witness.g"], "5");
    assert_eq!(joint["chi2"], "8");
    assert_eq!(joint["chi2_min"].as_interval().unwrap().lo, "484/65");
    assert_eq!(joint["low.chi2.hi"], "4");
    assert_eq!(joint["high.chi2.hi"], "4");
    assert_eq!(findings["frozen::small"].measures["witness.g"], "9/2");
    assert_eq!(findings["frozen::large"].measures["witness.g"], "37/7");
    assert_eq!(fixture.report(&[]).findings, *findings);
    for text in [&terminal, &plumb::report::render_receipt_summary(&receipt)] {
        for expected in [
            "verified     g = 5\n",
            "at witness   [high]  chi2 upper bound = 4\n",
            "at witness   [low]  chi2 upper bound = 4\n",
            "COMPARED(chi2=8 dimensionless)",
            "does not pool them into a joint chi2 cutoff",
        ] {
            assert!(text.contains(expected), "missing {expected} in {text}");
        }
        assert_eq!(text.matches("[evaluated separately]").count(), 2);
        for (block, g) in [("small", "9/2"), ("large", "37/7")] {
            let id = format!("frozen::{block} ");
            let score =
                format!("[evaluated separately] COMPARED(chi2=0 dimensionless) at g = {g} ");
            assert!(
                text.lines()
                    .any(|line| line.contains(&id) && line.contains(&score)),
                "{text}"
            );
        }
        assert!(!text.contains("484/65"), "{text}");
    }
    let markdown = fs::read_to_string(dir.join("report.md")).unwrap();
    for label in ["at witness", "[evaluated separately]", "joint chi2 cutoff"] {
        assert!(!markdown.contains(label), "{markdown}");
    }
}

#[test]
fn terminal_audit_never_promotes_a_partial_or_conflicting_witness() {
    let partial = FORCE_READINGS.replace(
        "scope frozen {",
        "scope frozen { open extra \"Missing data\"",
    );
    let conflict = FORCE_READINGS.replace("37 +-", "38 +-");
    for (library, status) in [
        (partial, AuditStatus::Incomplete),
        (conflict, AuditStatus::Contradicted),
    ] {
        let body = audit_mem(&library, FORCE_MODEL).to_audit_body(None);
        let summary = body.audit_summary.as_ref().unwrap();
        assert_eq!(summary.status, status);
        assert!(summary.tested_domain.witness_obligation.is_none());
        let text = plumb::report::render_terminal_summary(&body);
        assert!(!text.contains("at witness"), "{text}");
        assert!(!text.contains("verified assignment"), "{text}");
        assert_eq!(
            text.matches("[evaluated separately] COMPARED(chi2=0 dimensionless)")
                .count(),
            2
        );
        if status == AuditStatus::Incomplete {
            let joint = &body.findings["frozen::global_joint"];
            assert_eq!(joint.measures["witness.g"], "5");
            assert_eq!(joint.measures["low.chi2.hi"], "4");
        } else {
            assert!(
                text.contains("core [high,low]. Core chi2 >= 10.4 (52/5)"),
                "{text}"
            );
        }
    }
}

#[test]
fn terminal_audit_uses_the_linked_witness_and_keeps_overlapping_groups_intact() {
    let linked = FORCE_READINGS.replace(
        "check small: low accept chi2 <= 4",
        "check both: low, high accept chi2 <= 12 accept low.chi2 <= 4
         check local: low accept chi2 <= 4
         share witness with other
        }
        scope other {",
    );
    let body = audit_mem(&linked, FORCE_MODEL).to_audit_body(None);
    let text = plumb::report::render_terminal_summary(&body);
    assert!(
        text.contains("verified assignment in frozen::shared_witness"),
        "{text}"
    );
    assert_eq!(text.matches("at witness").count(), 3);
    assert!(
        text.contains("[low,high]  chi2 upper bound = 8\n"),
        "{text}"
    );
    assert!(text.contains("[low]  chi2 upper bound = 4\n"), "{text}");
    assert!(text.contains("[high]  chi2 upper bound = 4\n"), "{text}");
    assert_ne!(body.findings["frozen::both"].measures["low.chi2.hi"], "4");
    assert_ne!(
        body.findings["frozen::global_joint"].measures["witness.g"],
        "5"
    );
    assert!(
        text.lines()
            .any(|line| line.contains("frozen::global_joint ")
                && line.contains("[evaluated separately] COMPARED(")),
        "{text}"
    );
    assert_eq!(text.matches("[evaluated separately]").count(), 4);
}

#[test]
fn terminal_audit_leaves_single_fixed_checks_and_non_scores_alone() {
    let one = FORCE_READINGS.replace("check large: high accept chi2 <= 4", "");
    let point = FORCE_MODEL.replace("[1,8]", "[5,5]");
    let missing = FORCE_MODEL.replace("predict force.small = g * 4 N", "");
    for (model, expected) in [
        (point, "COMPARED(chi2=4 dimensionless)"),
        (missing, "BLOCKED(MissingBridge)"),
    ] {
        let body = audit_mem(&one, &model).to_audit_body(None);
        let text = plumb::report::render_terminal_summary(&body);
        assert!(text.contains(expected), "{text}");
        for label in ["at witness", "evaluated separately", "joint chi2 cutoff"] {
            assert!(!text.contains(label), "{text}");
        }
    }
    let contour = r#"
role signal
assumption stat.published: statistical
inference endpt: signal { noise published_interval(lower = 1, upper = 3, level = 0.9) assuming stat.published }
scope frozen { check edge: endpt by exclusion_contour }"#;
    let body = audit_mem(
        contour,
        "theory proposal { param x in [1,2] predict signal = x }",
    )
    .to_audit_body(None);
    let text = plumb::report::render_terminal_summary(&body);
    assert!(text.contains("by exclusion_contour"), "{text}");
    assert!(!text.contains("chi2"), "{text}");
}

#[test]
fn terminal_audit_distinguishes_a_systematic_shift_from_a_score_with_the_same_suffix() {
    let library = r#"
role reading
measurement chi2: reading {
  value 4
  bounded hi: abs(delta) <= 8 along 1
  noise gaussian(sigma = 1)
}
measurement b: reading = 0 +- 1
scope frozen { check left: chi2 accept chi2 <= 1 check right: b accept chi2 <= 1 }"#;
    let candidate = "theory proposal { param x in [0,0] predict reading = x }";
    let body = audit_mem(library, candidate).to_audit_body(None);
    let joint = &body.findings["frozen::global_joint"];
    assert_eq!(joint.disposition.class_key(), "systematics_limited");
    assert_eq!(joint.measures["witness.systematic.chi2.hi"], "4");
    let text = plumb::report::render_terminal_summary(&body);
    assert_eq!(text.matches("at witness").count(), 2);
    assert!(text.contains("[chi2]  chi2 upper bound = 0\n"), "{text}");
    assert!(text.contains("[b]  chi2 upper bound = 0\n"), "{text}");
    assert!(!text.contains("[witness.systematic]"), "{text}");
}

#[test]
fn terminal_audit_bounds_the_list_without_rounding_or_splitting_scores() {
    let mut library = String::from("role reading\n");
    for i in 0..10 {
        let value = if i == 0 { "1e-120" } else { "1" };
        library.push_str(&format!("measurement obs{i}: reading = {value} +- 3\n"));
    }
    library.push_str("scope frozen {\n");
    for i in 0..10 {
        library.push_str(&format!("check block{i}: obs{i} accept chi2 <= 1\n"));
    }
    library.push('}');
    let body = audit_mem(
        &library,
        "theory proposal { param x in [0,0] predict reading = x }",
    )
    .to_audit_body(None);
    let text = plumb::report::render_terminal_summary(&body);
    assert_eq!(text.matches("chi2 upper bound = 1/9\n").count(), 8);
    assert!(!text.contains("at witness   [obs0]"), "{text}");
    assert!(!text.contains("at witness   [obs9]"), "{text}");
    assert!(
        text.contains("See --json for omitted chi2 upper bounds (2)"),
        "{text}"
    );
    assert_eq!(
        body.findings["frozen::global_joint"].measures["obs0.chi2.hi"],
        format!("1/9{}", "0".repeat(240))
    );
}

#[test]
fn terminal_audit_distinguishes_the_conflict_core_from_the_full_minimum() {
    let library = r#"
role sample.mass: kg
measurement a: sample.mass = 84 +- 2 kg
measurement b: sample.mass = 94 +- 2 kg
measurement c: sample.mass = 93 +- 3 kg
scope frozen { check mass: a, b, c accept chi2 <= 12 }"#;
    let candidate = "theory proposal { predict sample.mass = 90 kg }";
    let mut body = audit_mem(library, candidate).to_audit_body(None);
    let finding = &body.findings["frozen::mass"];
    assert_eq!(finding.measures["conflict_core"], "a,b");
    assert_eq!(finding.measures["core.chi2_min.lo"], "13");
    assert!(plumb::report::format_finding_line(finding).contains("joint chi2 >= 13"));
    let text = plumb::report::render_terminal_summary(&body);
    assert!(text.contains("core [a,b]. Core chi2 >= 13"), "{text}");
    assert!(text.contains("Full check   minimum chi2 = 14\n"), "{text}");
    assert!(!text.contains("joint chi2 >= 13"), "{text}");
    assert!(!text.contains("evaluated separately"), "{text}");
    assert!(!text.contains("joint chi2 cutoff"), "{text}");
    // A non-point enclosure, a one-sided bound and no full score are distinct.
    let mut render = |entry: Option<(&str, plumb::domain::Measure)>| {
        let measures = &mut body.findings.get_mut("frozen::mass").unwrap().measures;
        measures.remove("chi2_min");
        measures.remove("chi2_min.lo");
        if let Some((key, value)) = entry {
            measures.insert(key.into(), value);
        }
        plumb::report::render_terminal_summary(&body)
    };
    let interval = plumb::domain::IntervalBound {
        lo: "13".into(),
        hi: "15".into(),
    };
    let text = render(Some(("chi2_min", interval.into())));
    assert!(
        text.contains("Full check   minimum chi2 in [13, 15]\n"),
        "{text}"
    );
    let text = render(Some(("chi2_min.lo", "27/2".into())));
    assert!(
        text.contains("Full check   minimum chi2 >= 13.5 (27/2)\n"),
        "{text}"
    );
    let text = render(None);
    assert!(text.contains("Core chi2 >= 13"), "{text}");
    assert!(!text.contains("Full check"), "{text}");
}

#[test]
fn terminal_audit_keeps_fractional_limits_and_scores_distinct() {
    let study = r#"
role lab.speed: m/s
measurement speed: lab.speed = 35.5 +- 0.2 m/s
scope frozen { check motion: speed accept chi2 <= 4 }"#;
    let theory = "theory proposal { predict lab.speed = 36 m/s }";
    let mut body = audit_mem(study, theory).to_audit_body(None);
    let original = body.clone();
    let text = plumb::report::render_terminal_summary(&body);
    assert!(
        text.contains("core [speed]. Core chi2 >= 6.25 (25/4)"),
        "{text}"
    );
    assert!(
        text.contains("Full check   minimum chi2 = 6.25 (25/4)\n"),
        "{text}"
    );
    assert_eq!(body, original);
    let key = "frozen::motion";
    assert_eq!(body.findings[key].measures["core.chi2_min.lo"], "25/4");
    let iv = plumb::domain::IntervalBound {
        lo: "25/4".into(),
        hi: "19/3".into(),
    };
    body.findings
        .get_mut(key)
        .unwrap()
        .measures
        .insert("chi2_min".into(), iv.into());
    let text = plumb::report::render_terminal_summary(&body);
    assert!(
        text.contains("Full check   minimum chi2 in [6.25 (25/4), 19/3]\n"),
        "{text}"
    );
    let measures = &mut body.findings.get_mut(key).unwrap().measures;
    measures.remove("chi2_min");
    measures.insert("chi2_min.lo".into(), "25/4".into());
    let text = plumb::report::render_terminal_summary(&body);
    assert!(text.contains("Core chi2 >= 6.25 (25/4)"), "{text}");
    assert!(!text.contains("Full check"), "{text}");

    let pass = audit_mem(&study.replace("<= 4", "<= 6.25"), theory).to_audit_body(None);
    let text = plumb::report::render_terminal_summary(&pass);
    assert!(
        text.contains("COMPARED(chi2=6.25 (25/4) dimensionless)"),
        "{text}"
    );
    assert_eq!(pass.findings[key].measures["chi2"], "25/4");
    assert!(!text.contains("Core chi2"), "{text}");
}

#[test]
fn terminal_audit_keeps_decimal_witness_scores_as_bounds() {
    let readings = FORCE_READINGS.replace("18 +-", "18.5 +-");
    let model = FORCE_MODEL.replace("[1,8]", "[5,5]");
    let body = audit_mem(&readings, &model).to_audit_body(None);
    let text = plumb::report::render_terminal_summary(&body);
    assert!(
        text.contains("[low]  chi2 upper bound = 2.25 (9/4)\n"),
        "{text}"
    );
    assert!(text.contains("[high]  chi2 upper bound = 4\n"), "{text}");
    assert_eq!(
        body.findings["frozen::global_joint"].measures["low.chi2.hi"],
        "9/4"
    );
}

#[test]
fn terminal_audit_outward_bounds_long_conflict_scores_without_changing_the_receipt() {
    let study = r#"
role lab.speed: m/s
measurement speed: lab.speed = 35.5 +- 0.2 m/s
scope frozen { check motion: speed accept chi2 <= 4 }"#;
    let theory = "theory proposal { predict lab.speed = 36 m/s }";
    let fixture = Fixture::new(study, theory);
    let dir = fixture.dir.path().join("results");
    assert!(
        fixture
            .audit(&["--out", dir.to_str().unwrap()])
            .status
            .success()
    );
    let mut receipt = plumb::runner::load_receipt(&dir.join("receipt.json")).unwrap();
    // The paired-stellar live study produces a similarly long rational near 19.77648522.
    let long = format!("1977648522{}1/1{}", "0".repeat(460), "0".repeat(469));
    let finding = receipt.body.findings.get_mut("frozen::motion").unwrap();
    finding
        .measures
        .insert("core.chi2_min.lo".into(), long.clone().into());
    finding.measures.insert(
        "chi2_min".into(),
        plumb::domain::IntervalBound {
            lo: long.clone(),
            hi: long.clone(),
        }
        .into(),
    );
    let body_before = receipt.body.clone();
    for text in [
        plumb::report::render_terminal_summary(&receipt.body),
        plumb::report::render_receipt_summary(&receipt),
    ] {
        assert!(
            text.contains("Core chi2 >= 19.77648522 (outward; --json for exact)"),
            "{text}"
        );
        assert!(
            text.contains("Full check   minimum chi2 in [19.77648522, 19.77648523] (outward; --json for exact)"),
            "{text}"
        );
        assert!(!text.contains(&long), "{text}");
    }
    assert_eq!(receipt.body, body_before);
    assert!(
        !plumb::report::format_finding_line(&receipt.body.findings["frozen::motion"])
            .contains("outward")
    );
    assert!(!plumb::report::render_markdown(&receipt).contains("outward"));
    assert!(
        serde_json::to_string(&receipt.body)
            .unwrap()
            .contains(&long)
    );
    let measures = &mut receipt
        .body
        .findings
        .get_mut("frozen::motion")
        .unwrap()
        .measures;
    measures.insert("core.chi2_min.lo".into(), "25/4".into());
    measures.remove("chi2_min");
    measures.insert("chi2_min.lo".into(), long.into());
    let text = plumb::report::render_terminal_summary(&receipt.body);
    assert!(
        text.contains("Full check   minimum chi2 >= 19.77648522 (outward; --json for exact)"),
        "{text}"
    );
}

#[test]
fn terminal_audit_keeps_long_passing_scores_directional() {
    let study = r#"
role lab.speed: m/s
measurement speed: lab.speed = 35.5 +- 0.2 m/s
scope frozen { check motion: speed accept chi2 <= 25 }"#;
    let theory = "theory proposal { predict lab.speed = 36 m/s }";
    let mut body = audit_mem(study, theory).to_audit_body(None);
    let long = format!("1977648522{}1/1{}", "0".repeat(460), "0".repeat(469));
    let finding = body.findings.get_mut("frozen::motion").unwrap();
    if let Disposition::Evaluated {
        outcome: plumb::domain::Outcome::Compared { record },
    } = &mut finding.disposition
    {
        record.metric = "chi2.hi".into();
        record.value = long.clone().into();
    } else {
        panic!("expected a passing comparison");
    }
    finding.measures.remove("chi2");
    finding
        .measures
        .insert("chi2.hi".into(), long.clone().into());
    let text = plumb::report::render_terminal_summary(&body);
    assert!(
        text.contains("COMPARED(chi2.hi <= 19.77648523 dimensionless; outward; --json for exact)"),
        "{text}"
    );
    assert!(!text.contains(&long), "{text}");

    let finding = body.findings.get_mut("frozen::motion").unwrap();
    if let Disposition::Evaluated {
        outcome: plumb::domain::Outcome::Compared { record },
    } = &mut finding.disposition
    {
        record.metric = "chi2".into();
    }
    let text = plumb::report::render_terminal_summary(&body);
    assert!(
        text.contains(
            "COMPARED(chi2 in [19.77648522, 19.77648523] dimensionless; outward; --json for exact)"
        ),
        "{text}"
    );
    assert!(!text.contains("chi2=19.77648522"), "{text}");
}

#[test]
fn terminal_audit_outward_bounds_near_a_cut_and_very_large_scores() {
    let study = format!(
        "role reading\nmeasurement sample: reading = 2.{}1 +- 1\nscope frozen {{ check motion: sample accept chi2 <= 4 }}",
        "0".repeat(110)
    );
    let theory = "theory proposal { predict reading = 0 }";
    let mut body = audit_mem(&study, theory).to_audit_body(None);
    assert_eq!(
        body.audit_summary.as_ref().unwrap().status,
        AuditStatus::Contradicted
    );
    assert!(
        body.findings["frozen::motion"].measures["core.chi2_min.lo"]
            .as_str()
            .unwrap()
            .len()
            > 192
    );
    let text = plumb::report::render_terminal_summary(&body);
    assert!(
        text.contains("Core chi2 >= 4 (outward; --json for exact)"),
        "{text}"
    );
    assert!(
        text.contains("minimum chi2 in [4, 4.00000001] (outward; --json for exact)"),
        "{text}"
    );
    assert!(!text.contains("minimum chi2 = 4"), "{text}");

    let huge = format!("1{}", "0".repeat(300));
    let finding = body.findings.get_mut("frozen::motion").unwrap();
    finding
        .measures
        .insert("core.chi2_min.lo".into(), huge.clone().into());
    finding.measures.insert(
        "chi2_min".into(),
        plumb::domain::IntervalBound {
            lo: huge.clone(),
            hi: huge.clone(),
        }
        .into(),
    );
    let text = plumb::report::render_terminal_summary(&body);
    assert!(
        text.contains("Core chi2 >= 1e300 (outward; --json for exact)"),
        "{text}"
    );
    assert!(
        text.contains("minimum chi2 in [1e300, 2e300] (outward; --json for exact)"),
        "{text}"
    );
    assert!(!text.contains(&huge), "{text}");
}

#[test]
fn terminal_audit_refusals_do_not_gain_score_bounds() {
    let study = r#"
role lab.speed: m/s
measurement speed: lab.speed = 35.5 +- 0.2 m/s
scope frozen { check motion: speed accept chi2 <= 4 }"#;
    let mut body = audit_mem(study, "theory proposal {}").to_audit_body(None);
    let finding = body.findings.get_mut("frozen::motion").unwrap();
    assert_eq!(finding.disposition.class_key(), "blocked");
    finding
        .measures
        .insert("chi2".into(), format!("1{}", "0".repeat(300)).into());
    let text = plumb::report::render_terminal_summary(&body);
    assert!(text.contains("BLOCKED(MissingBridge)"), "{text}");
    assert!(!text.contains("outward"), "{text}");
    assert!(!text.contains("chi2 in ["), "{text}");
}

#[test]
fn frozen_scope_discovers_reduction_tightens_bounds_and_persists_provenance() {
    let f = Fixture::new(LIBRARY, CANDIDATE);
    let r = f.report(&[]);
    let body = r.to_audit_body(None);
    assert_eq!(body.scope_id.as_deref(), Some("frozen"));
    assert_eq!(body.coverage.incomplete, Some(1));
    let summary = body.audit_summary.as_ref().unwrap();
    assert_eq!(summary.coverage, ScopeCoverage::Incomplete);
    assert_eq!(summary.empirical, EmpiricalResult::Undetermined);
    assert_eq!(summary.next_action, plumb::domain::NextAction::SupplyData);
    assert!(summary.tested_domain.witness_obligation.is_none());
    assert!(body.axiom_summary.counts.open_premises > 0);
    for filter in ["undetermined", "incomplete", "open_premises"] {
        let out = f.audit(&["--json", "--deny", filter]);
        assert_eq!(out.status.code(), Some(1), "{out:?}");
        assert_eq!(serde_json::from_slice::<Report>(&out.stdout).unwrap(), r);
    }
    assert_eq!(
        body.findings["unknown"].disposition.class_key(),
        "unassessed"
    );
    assert_eq!(
        body.findings["identity"].disposition.class_key(),
        "conditional_result"
    );
    let loose = &body.findings["frozen::local"];
    let joint = &body.findings["frozen::global_joint"];
    assert_eq!(joint.disposition.class_key(), "compared", "{joint:?}");
    for (name, by) in [
        ("calibration.reviewed", "candidate proposal.particle.delta"),
        ("regime.cand.new", "candidate proposal"),
    ] {
        assert_eq!(
            joint.assumptions.assumptions[name].introduced_by.as_deref(),
            Some(by)
        );
    }
    let bound = |f: &Finding| {
        let x = f.measures["param.x"].as_interval().unwrap();
        crate::support::Interval::new(Rat::parse(&x.lo).unwrap(), Rat::parse(&x.hi).unwrap())
    };
    assert!(bound(loose).lo < bound(joint).lo);
    assert!(bound(joint).hi < bound(loose).hi);
    assert!(bound(joint).lo <= Rat::new(-1, 4));
    assert!(bound(joint).hi >= Rat::new(1, 4));
    assert!(
        body.findings["frozen::distant"]
            .bridge_id
            .as_deref()
            .unwrap()
            .contains("propagate")
    );
    let dir = f.dir.path().join("attempt");
    let terminal = f.audit(&["--out", dir.to_str().unwrap()]);
    let text = String::from_utf8(terminal.stdout).unwrap();
    assert!(text.contains("scope=frozen") && text.contains("param.x:") && text.contains(" .. "));
    assert_eq!(
        plumb::runner::load_receipt(&dir.join("receipt.json"))
            .unwrap()
            .body,
        body
    );
}

#[test]
fn reviewed_reduction_reaches_conflict_without_candidate_naming_the_field() {
    let r = audit_mem(
        &LIBRARY.replace(
            "value 0\n  noise gaussian(sigma = 0.25)",
            "value 30\n  noise gaussian(sigma = 0.25)",
        ),
        CANDIDATE,
    );
    assert!(!CANDIDATE.contains("cosmo") && !CANDIDATE.contains("far"));
    assert_eq!(
        r.findings["frozen::local"].disposition.class_key(),
        "compared"
    );
    assert_eq!(
        r.findings["frozen::distant"].disposition.class_key(),
        "conflict"
    );
    assert_eq!(
        r.findings["frozen::distant"].measures["conflict_core"],
        "far"
    );
}

#[test]
fn independent_blocks_require_one_shared_assignment_including_multi_observation_budgets() {
    let shifted = LIBRARY.replace(
        "value 0\n  noise gaussian(sigma = 0.25)",
        "value 6\n  noise gaussian(sigma = 0.25)",
    );
    let r = audit_mem(&shifted, CANDIDATE);
    for name in ["frozen::distant", "frozen::local"] {
        assert_eq!(r.findings[name].disposition.class_key(), "compared");
    }
    assert_eq!(
        r.findings["frozen::global_joint"].disposition.class_key(),
        "conflict"
    );

    // The combined metric of two independent N(0,1) probes requires 2*x² <= 1.
    // x=0.8 would satisfy both marginal budgets individually.
    let grouped = LIBRARY.replace("scope frozen {", "measurement twin : particle.delta {\n  value 0\n  noise gaussian(sigma = 1)\n}\nscope frozen {")
        .replace("local: near accept chi2 <= 4", "local: near, twin accept chi2 <= 1")
        .replace("value 0\n  noise gaussian(sigma = 0.25)", "value 0.8\n  noise gaussian(sigma = 0.01)");
    let r = audit_mem(&grouped, CANDIDATE);
    assert_eq!(
        r.findings["frozen::global_joint"].disposition.class_key(),
        "conflict"
    );

    let impossible = grouped.replace(
        "measurement twin : particle.delta {\n  value 0",
        "measurement twin : particle.delta {\n  value 30",
    );
    let r = audit_mem(&impossible, CANDIDATE);
    let core = &r.findings["frozen::global_joint"].measures;
    assert_eq!(core["conflict_core"], "twin");
    assert_eq!(core["conflict_core.minimal"], "proved");
}

#[test]
fn missing_routes_grants_ambiguity_and_upstream_failures_are_visible() {
    let missing = LIBRARY.replace(
        "rule propagate : (particle.delta) -> cosmo.ruler\n  grants calibration.reviewed\n  = delta",
        "",
    );
    let missing = missing.replace("conditioned on standard requires calibration.reviewed", "");
    let r = audit_mem(&missing, CANDIDATE);
    assert_eq!(
        reason(&r.findings["frozen::distant"]),
        RefusalReason::MissingBridge
    );
    assert_eq!(r.coverage.incomplete, Some(2));
    let ambiguous = LIBRARY.replace(
        "claim identity",
        "rule alternate : (particle.delta) -> cosmo.ruler\n  = delta\nclaim identity",
    );
    let r = audit_mem(&ambiguous, CANDIDATE);
    assert_eq!(
        reason(&r.findings["frozen::distant"]),
        RefusalReason::AmbiguousBridge
    );
    let no_grant = LIBRARY.replace("  grants calibration.reviewed\n", "");
    let r = audit_mem(
        &no_grant.replace(
            "near accept chi2 <= 4",
            "near accept chi2 <= 4 after distant",
        ),
        CANDIDATE,
    );
    assert_eq!(
        reason(&r.findings["frozen::distant"]),
        RefusalReason::IncompatibleConditioning
    );
    assert_eq!(
        reason(&r.findings["frozen::local"]),
        RefusalReason::BlockedByUpstream
    );
    assert!(r.findings["frozen::local"].observed.is_empty());
}

#[test]
fn forbidden_declarations_shadowing_and_candidate_scopes_are_diagnostics() {
    for item in [
        "measurement forged : particle.delta {\n  value 0\n}",
        "inference forged : particle.delta {\n  value 0\n}",
        "benchmark forged : particle.delta {\n  value 0\n}",
        "artifact forged : Axes from \"data.json\" rows 1",
        "table forged (v)\n  | row => 1",
        "nuisance forged : mag ~ gaussian(sigma = 1 mag)",
        "bounded forged : abs(delta) <= 1",
        "convention forged : Dimensionless = 1",
        "role forged : Dimensionless",
        "rule forged : (particle.delta) -> cosmo.ruler\n  = delta",
        "condition forged(T : Theory) = 1 == 1",
        "compare forged: near ~ proposal\n  by consistency_graph",
        "scope frozen {}",
    ] {
        refuses_mem(LIBRARY, &format!("{CANDIDATE}\n{item}"), "P0342");
    }
    for item in ["assumption calibration.reviewed : regime", "def far = 1"] {
        refuses_mem(LIBRARY, &format!("{CANDIDATE}\n{item}"), "P0341");
    }
    refuses_mem(
        &LIBRARY.replace("scope frozen {", "scope other {"),
        &format!("{CANDIDATE}\nscope frozen {{\n}}"),
        "P0342",
    );
}

#[test]
fn witnesses_are_strict_typed_and_inside_the_theory_box() {
    let f = Fixture::new(LIBRARY, CANDIDATE);
    let witness = f.dir.path().join("point.json");
    let args = ["--witness", witness.to_str().unwrap()];
    for (json, message) in [
        (r#"{"x":"0","x":"1"}"#, "duplicate"),
        (r#"{"x":0}"#, "string"),
        (r#"{"x":"0 +"}"#, "expression"),
        (r#"{"x":"missing"}"#, "P0120"),
        (r#"{"x":"1 Mpc"}"#, "P0301"),
        (r#"{"x":"\"hello\""}"#, "constant real quantity"),
    ] {
        fs::write(&witness, json).unwrap();
        f.refuses(&args, message);
    }
    fs::write(&witness, "{}").unwrap();
    assert_eq!(
        reason(&f.report(&args).findings["frozen::local"]),
        RefusalReason::DomainViolation
    );
    fs::write(&witness, r#"{"x":"20"}"#).unwrap();
    assert_eq!(
        reason(&f.report(&args).findings["frozen::local"]),
        RefusalReason::DomainViolation
    );
    fs::write(&witness, r#"{"x":"1/8"}"#).unwrap();
    assert_eq!(
        f.report(&args).findings["frozen::global_joint"].measures["witness.x"],
        "1/8"
    );
}

#[test]
fn referee_policy_formats_and_resolves() {
    let library = LIBRARY.replace("scope frozen {", "theory reference {}\nscope frozen {\n  baseline reference\n  alpha 0.01\n  limit price <= 10, free_parameters <= 2\n  allow calibration.reviewed");
    let candidate = CANDIDATE.replace(
        "predict particle.delta = x",
        "predict particle.delta = x\n predict cosmo.ruler = x",
    );
    let library = library.replace(": regime", ": ontology");
    assert_eq!(
        reason(
            &audit_mem(
                &library.replace("allow calibration.reviewed", ""),
                &candidate
            )
            .findings["frozen::distant"]
        ),
        RefusalReason::IncompatibleConditioning
    );
    let f = Fixture::new(&library, &candidate);
    let file = f.std.join("referee.plumb");
    for args in [vec!["fmt"], vec!["fmt", "--check"]] {
        assert!(
            Command::new(env!("CARGO_BIN_EXE_plumb"))
                .args(args)
                .arg(&file)
                .status()
                .unwrap()
                .success()
        );
    }
    lock_dir(&f.std).unwrap();
    assert_eq!(
        f.report(&[]).findings["frozen::distant"]
            .disposition
            .class_key(),
        "compared"
    );
    for (replacement, code) in [
        ("baseline missing", "P0120"),
        ("alpha 1.2", "P0102"),
        ("alpha 0.01", "P0105"),
    ] {
        refuses_mem(
            &library.replace("baseline reference", replacement),
            CANDIDATE,
            code,
        );
    }
}

#[test]
fn scope_format_resolution_dependencies_and_ir_are_checked() {
    let f = Fixture::new(LIBRARY, CANDIDATE);
    let module = f.std.join("referee.plumb");
    for args in [vec!["fmt"], vec!["fmt", "--check"]] {
        assert!(
            Command::new(env!("CARGO_BIN_EXE_plumb"))
                .args(args)
                .arg(&module)
                .status()
                .unwrap()
                .success()
        );
    }
    lock_dir(&f.std).unwrap();
    let old = f.report(&[]).ir_sha256;
    let changed = Fixture::new(
        &LIBRARY.replace("near accept chi2 <= 4", "near accept chi2 < 4"),
        CANDIDATE,
    );
    assert_ne!(old, changed.report(&[]).ir_sha256);
    for (from, to, code) in [
        ("after identity", "after distant", "P0330"),
        ("after identity", "after absent", "P0120"),
        ("far.chi2 <=", "near.chi2 <=", "P0120"),
        ("local: near", "local: identity", "P0120"),
        ("local: near", "distant: near", "P0121"),
        ("local: near", "global_joint: near", "P0121"),
        ("near accept chi2 <= 4", "near", "P0102"),
    ] {
        refuses_mem(&LIBRARY.replace(from, to), CANDIDATE, code);
    }
}

#[test]
fn pinned_libraries_and_workspace_are_verified_independently_of_candidate_imports() {
    let f = Fixture::new(LIBRARY, CANDIDATE);
    fs::write(
        f.std.join("referee.plumb"),
        LIBRARY.replace("<= 4", "<= 400"),
    )
    .unwrap();
    f.refuses(&[], "lockfile pin");
    let dir = tempdir().unwrap();
    let ws = dir.path().join("workspace");
    fs::create_dir(&ws).unwrap();
    fs::write(ws.join("referee.plumb"), LIBRARY).unwrap();
    fs::write(ws.join("candidate.plumb"), CANDIDATE).unwrap();
    lock_dir(&ws).unwrap();
    let run = |locked| {
        plumb::runner::run_audit(
            &ws.join("candidate.plumb"),
            plumb::runner::AuditSelection {
                theory: Some("proposal"),
                scope: Some("frozen"),
                witness: None,
            },
            plumb::runner::RunOptions {
                cache: false,
                locked,
                ..Default::default()
            },
        )
    };
    let original = run(false).unwrap();
    assert_eq!(
        original.report.findings["frozen::global_joint"]
            .disposition
            .class_key(),
        "compared"
    );
    fs::write(
        ws.join("candidate.plumb"),
        format!("{CANDIDATE}\n-- live edit"),
    )
    .unwrap();
    let live = run(false).unwrap();
    assert_eq!(original.report, live.report);
    assert_ne!(
        original.receipt.envelope.inputs_sha256,
        live.receipt.envelope.inputs_sha256
    );
    assert!(
        run(true)
            .unwrap_err()
            .to_string()
            .contains("candidate.plumb")
    );
    fs::write(ws.join("referee.plumb"), LIBRARY.replace("<= 4", "<= 400")).unwrap();
    let error = run(false).unwrap_err();
    assert_eq!(error.exit_code(), 2);
    assert!(error.to_string().contains("lockfile pin"));
}

#[test]
fn shared_posterior_marginals_are_kept_separate_and_the_independent_probe_is_tested() {
    let same_origin = LIBRARY
        .replace(
            "measurement near",
            "inference shared_posterior : particle.delta {\n}\ninference near",
        )
        .replace(
            "  value 0\n  noise",
            "  derived from shared_posterior\n  value 0\n  noise",
        );
    let r = audit_mem(&same_origin, CANDIDATE);
    assert_eq!(r.coverage.incomplete, Some(1));
    assert!(r.coverage.joint_excluded.is_empty());
    assert_eq!(
        reason(&r.findings["frozen::global_joint"]),
        RefusalReason::UnknownDatasetDependence
    );
    let attempted = &r.findings["frozen::global_joint"].observed;
    assert_eq!(
        attempted
            .iter()
            .map(|o| o.name.as_str())
            .collect::<Vec<_>>(),
        ["near", "far"]
    );
    assert_eq!(attempted[0].lineage.origins, attempted[1].lineage.origins);
    assert!(
        !r.findings["frozen::global_joint"]
            .measures
            .contains_key("q_dmap")
    );

    let without_open = same_origin.replace("  open unknown \"No catalogue entry\"\n", "");
    let r = audit_mem(&without_open, CANDIDATE);
    for id in ["frozen::local", "frozen::distant"] {
        assert_eq!(r.findings[id].disposition.class_key(), "compared");
    }
    assert_eq!(r.coverage.incomplete, Some(0));
    assert!(r.coverage.joint_excluded.is_empty());
    assert_eq!(r.coverage.counts["blocked"], 1);
    assert_eq!(
        r.coverage.first_blocked.as_deref(),
        Some("frozen::global_joint")
    );
    assert_eq!(
        reason(&r.findings["frozen::global_joint"]),
        RefusalReason::UnknownDatasetDependence
    );
    assert_eq!(r.audit_summary.unwrap().status, AuditStatus::Incomplete);

    let split = without_open.replace(
        "  check distant: far accept far.chi2 <= 1 after identity\n  check identity",
        "  share witness with companion",
    ) + "\nscope companion {\n  check distant: far accept far.chi2 <= 1 after identity\n  check identity\n}";
    let r = audit_mem(&split, CANDIDATE);
    let shared = &r.findings["frozen::shared_witness"];
    assert_eq!(reason(shared), RefusalReason::UnknownDatasetDependence);
    assert_eq!(shared.observed.len(), 2);
    assert_ne!(shared.observed[0].name, shared.observed[1].name);
    assert_eq!(r.audit_summary.unwrap().status, AuditStatus::Incomplete);

    let mixed = same_origin.replace("scope frozen {", "measurement independent : particle.delta {\n  value 8\n  noise gaussian(sigma = 1)\n}\nscope frozen {\n  check third: independent accept chi2 <= 1");
    let r = audit_mem(&mixed, CANDIDATE);
    let joint = &r.findings["frozen::global_joint"];
    assert_eq!(joint.disposition.class_key(), "conflict");
    assert!(
        joint.measures["joint.excluded"]
            .as_str()
            .unwrap()
            .contains("shared_posterior")
    );
    assert_eq!(
        joint.measures["joint.blocks"],
        "frozen::third,frozen::local"
    );
    assert_eq!(
        joint
            .observed
            .iter()
            .map(|o| o.name.as_str())
            .collect::<Vec<_>>(),
        ["independent", "near"]
    );
    assert_eq!(
        joint.observed[1].lineage.origins.iter().collect::<Vec<_>>(),
        ["std.referee.shared_posterior"]
    );
    assert!(joint.measures.contains_key("q_dmap"));
    for name in ["local", "distant", "third"] {
        assert_eq!(
            r.findings[&format!("frozen::{name}")]
                .disposition
                .class_key(),
            "compared"
        );
    }
}

#[test]
fn candidate_helpers_cannot_supply_referee_data_or_missing_library_premises() {
    let f = Fixture::new(LIBRARY, &format!("import helper\n{CANDIDATE}"));
    fs::write(
        f.dir.path().join("helper.plumb"),
        "rule fake : (particle.delta) -> cosmo.ruler\n  = delta\n",
    )
    .unwrap();
    f.refuses(&[], "P0342");
    let f = Fixture::new(
        &LIBRARY.replace("requires calibration.reviewed", "requires regime.cand.new"),
        CANDIDATE,
    );
    f.refuses(&[], "P0120");
    let f = Fixture::new(&format!("import std.absent\n{LIBRARY}"), CANDIDATE);
    f.refuses(&[], "P0122");
}

#[test]
fn an_external_witness_is_validated_across_blocks_reading_different_parameters() {
    let lib = LIBRARY.replace(
        "rule propagate : (particle.delta) -> cosmo.ruler\n  grants calibration.reviewed\n  = delta",
        "",
    );
    let candidate = CANDIDATE.replace(
        "  assume regime.cand.new",
        "  param y : Dimensionless in [-5, 5]\n  assume regime.cand.new",
    );
    let candidate = candidate.replace(
        "  assume regime.cand.new",
        "  assume regime.cand.new\n  predict cosmo.ruler = y assuming calibration.reviewed",
    );
    let lib = lib.replace("conditioned on standard requires calibration.reviewed", "");
    let f = Fixture::new(&lib, &candidate);
    let witness = f.dir.path().join("point.json");
    fs::write(&witness, r#"{"x":"1","y":"1/8"}"#).unwrap();
    let args = ["--witness", witness.to_str().unwrap()];
    let r = f.report(&args);
    for key in ["local", "distant", "global_joint"] {
        let finding = &r.findings[&format!("frozen::{key}")];
        assert_eq!(finding.disposition.class_key(), "compared");
        assert_eq!(finding.measures["witness.x"], "1");
        assert_eq!(finding.measures["witness.y"], "1/8");
    }
    fs::write(&witness, r#"{"x":"1","y":"6"}"#).unwrap();
    assert_eq!(
        reason(&f.report(&args).findings["frozen::local"]),
        RefusalReason::DomainViolation
    );
}

#[test]
fn a_grant_under_an_import_alias_keeps_premise_identity_but_no_authority() {
    let lib = LIBRARY
        .replace("  grants calibration.reviewed\n", "")
        .replace("calibration.reviewed", "reviewed");
    let candidate = format!(
        "import std.referee (reviewed as accepted)\n{}",
        CANDIDATE.replace("calibration.reviewed", "accepted")
    );
    let r = audit_mem(&lib, &candidate);
    let far = &r.findings["frozen::distant"];
    assert!(
        matches!(&far.disposition, Disposition::Blocked { reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(req), detail } if req == "reviewed" && detail.contains("the scope's `allow` policy does not list"))
    );
    assert_eq!(
        far.assumptions.assumptions["reviewed"]
            .introduced_by
            .as_deref(),
        Some("candidate proposal.particle.delta")
    );
}

#[test]
fn candidate_grant_hints_follow_the_failed_conditioning_path() {
    let library = r#"
assumption reviewed: regime
role probe.input
role probe.output
role probe.other
inference sample: probe.output = 0 +- 1 { conditioned on reference requires reviewed }
measurement other: probe.other = 0 +- 1 {}
rule convert: (probe.input) -> probe.output requires reviewed = input
scope frozen {
  check one: sample accept chi2 <= 1
  check both: sample, other accept chi2 <= 1
}
"#;
    let candidate = r#"
theory alternate {
  assume reviewed
  predict probe.input = 7
}
theory proposal {
  predict probe.input = 0
  predict probe.other = 0 assuming reviewed
}
"#;
    for (library, origin) in [
        (library.to_owned(), "rule `convert`"),
        (
            library.replace("requires reviewed = input", "= input"),
            "`sample` is conditioned",
        ),
    ] {
        for (assertion, selected) in [("", false), (" assuming reviewed", true)] {
            let candidate = candidate.replace(
                "predict probe.input = 0",
                &format!("predict probe.input = 0{assertion}"),
            );
            let report = audit_mem(&library, &candidate);
            for key in ["frozen::one", "frozen::both"] {
                let Disposition::Blocked {
                    reason: RefusalReason::IncompatibleConditioning,
                    blocked_by: Some(missing),
                    detail,
                } = &report.findings[key].disposition
                else {
                    panic!(
                        "expected a conditioning refusal on {key}: {:?}",
                        report.findings[key]
                    );
                };
                assert_eq!(missing, "reviewed");
                assert!(detail.starts_with(origin), "{detail}");
                assert_eq!(
                    detail.split_once(". Candidate ").map(|(_, hint)| hint),
                    selected.then_some("`proposal.probe.input` asserts it, but the scope's `allow` policy does not list `reviewed`"),
                    "{detail}"
                );
            }
        }
    }
}

#[test]
fn candidate_helper_grants_are_disclosed_only_under_audit() {
    let library = LIBRARY.replace("  grants calibration.reviewed\n", "");
    let fixture = Fixture::new(
        &library,
        "import helper\ntheory proposal extends helper_model {}",
    );
    fs::write(
        fixture.dir.path().join("helper.plumb"),
        format!(
            "import std.referee\n{}",
            CANDIDATE.replace("theory proposal", "theory helper_model")
        ),
    )
    .unwrap();
    let report = fixture.report(&[]);
    assert!(
        matches!(&report.findings["frozen::distant"].disposition, Disposition::Blocked {reason: RefusalReason::IncompatibleConditioning, detail, ..} if detail.contains("Candidate `helper_model.particle.delta` asserts it"))
    );
    fs::write(&fixture.target, "import helper\nimport std.referee\ntheory proposal extends helper_model {}\ncompare plain: far ~ proposal\n at x = 0\n accept chi2 <= 1\n by gaussian_ldlt").unwrap();
    let plain = plumb::runner::run_check(
        &fixture.target,
        plumb::runner::RunOptions {
            std_root: Some(&fixture.std),
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(
        plain.report.findings["plain"].disposition.class_key(),
        "compared"
    );
}

#[test]
fn another_scope_cannot_add_dependencies_to_the_selected_referee() {
    let library = format!(
        "{LIBRARY}\nscope other {{\n  check identity after gap\n  open gap \"A separate scope's upstream\"\n}}\n"
    );
    let r = audit_mem(&library, CANDIDATE);
    assert_eq!(
        r.findings["identity"].disposition.class_key(),
        "conditional_result"
    );
    assert_eq!(
        r.findings["frozen::distant"].disposition.class_key(),
        "compared"
    );
    assert!(!r.findings.contains_key("gap"));
    assert_eq!(
        r.to_audit_body(Some("other".into())).scope_id.as_deref(),
        Some("frozen")
    );
}

#[test]
fn alpha_referee_reaches_the_clock_through_h0_and_refutes_the_ppm_branches() {
    let target = repo_root().join("examples/atomic/varying_alpha.plumb");
    let audit = |theory: &str| {
        plumb::runner::run_audit(
            &target,
            plumb::runner::AuditSelection {
                theory: Some(theory),
                scope: Some("std.atomic.alpha_variation"),
                witness: None,
            },
            plumb::runner::RunOptions {
                std_root: Some(&repo_root().join("std")),
                ..Default::default()
            },
        )
        .unwrap()
        .receipt
        .body
    };
    let class = |body: &plumb::domain::AuditBody, name: &str| {
        body.findings[&format!("std.atomic.alpha_variation::{name}")]
            .disposition
            .class_key()
    };
    let allowed = audit("log_varying_alpha_clock_allowed");
    for name in ["espresso", "clocks", "global_joint"] {
        assert_eq!(class(&allowed, name), "compared", "{name}");
    }
    let clocks = &allowed.findings["std.atomic.alpha_variation::clocks"];
    assert_eq!(
        clocks.bridge_id.as_deref(),
        Some(
            "alpha_drift_from_log_slope(log_varying_alpha.atomic.alpha_log_slope,log_varying_alpha.cosmo.hubble_constant)"
        )
    );
    let ledger = &clocks.assumptions.assumptions;
    assert!(ledger.contains_key("regime.alpha_log_slope_today"));
    assert!(ledger.contains_key("ontology.cand.light_scalar_alpha_coupling"));
    assert_eq!(allowed.coverage.incomplete, Some(1));

    // The quasar accepts either ppm-level branch; the clock, reached only through the reduction, refutes both.
    for theory in ["log_varying_alpha_rising", "log_varying_alpha_falling"] {
        let body = audit(theory);
        assert_eq!(class(&body, "espresso"), "compared", "{theory}");
        for name in ["clocks", "global_joint"] {
            assert_eq!(class(&body, name), "conflict", "{theory} {name}");
            assert_eq!(
                body.findings[&format!("std.atomic.alpha_variation::{name}")].measures["conflict_core"],
                "filzinger_2023_alpha_drift"
            );
        }
    }
}

#[test]
fn inline_audit_executes_the_frozen_referee_and_quarantines_the_entry() {
    let candidate = format!("{CANDIDATE}\naudit proposal against frozen");
    let fixture = Fixture::new(LIBRARY, &candidate);
    let check = |fixture: &Fixture| {
        plumb::runner::run_check(
            &fixture.target,
            plumb::runner::RunOptions {
                std_root: Some(&fixture.std),
                ..Default::default()
            },
        )
    };
    assert_eq!(check(&fixture).unwrap().report, fixture.report(&[]));

    let live = tempdir().unwrap();
    let target = live.path().join("proposal.plumb");
    let referee = live.path().join("referee.plumb");
    fs::write(&target, &candidate).unwrap();
    lock_dir(live.path()).unwrap();
    fs::write(&referee, LIBRARY).unwrap();
    let run = || {
        Command::new(env!("CARGO_BIN_EXE_plumb"))
            .args(["check", "--json"])
            .arg(&target)
            .output()
            .unwrap()
    };
    let refused = |message: &str| {
        let output = run();
        assert_eq!(output.status.code(), Some(2), "{output:?}");
        let error: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        assert!(
            error["message"].as_str().unwrap().contains(message),
            "{error}"
        );
    };
    refused("referee.plumb` is not pinned");
    lock_dir(live.path()).unwrap();
    let helper = live.path().join("helper.plumb");
    fs::write(&target, format!("import helper\n{candidate}")).unwrap();
    for shift in [1, 2] {
        fs::write(&helper, format!("def candidate_shift = {shift}\n")).unwrap();
        let output = run();
        assert!(output.status.success(), "{output:?}");
        let report: Report = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(report.scope_id.as_deref(), Some("frozen"));
        assert!(report.audit_summary.is_some());
    }
    fs::write(&referee, format!("{LIBRARY}\n-- referee edit\n")).unwrap();
    refused("referee.plumb` does not match its lockfile pin");

    let std_library = LIBRARY.replace("scope frozen", "scope std.frozen");
    let std_candidate = candidate.replace("against frozen", "against std.frozen");
    let std_fixture = Fixture::new(&std_library, &std_candidate);
    fs::write(
        std_fixture.dir.path().join("helper.plumb"),
        "def candidate_shift = 2\n",
    )
    .unwrap();
    fs::write(
        &std_fixture.target,
        format!("import helper\n{std_candidate}"),
    )
    .unwrap();
    assert_eq!(
        check(&std_fixture).unwrap().report.scope_id.as_deref(),
        Some("std.frozen")
    );
    assert!(!std_fixture.dir.path().join("plumb.lock").exists());
    for (extra, code) in [
        ("scope fake {}", "P0342"),
        ("measurement fake : particle.delta = 0 +- 1", "P0342"),
        ("def near = 1", "P0341"),
    ] {
        let fixture = Fixture::new(LIBRARY, &format!("{candidate}\n{extra}"));
        assert!(check(&fixture).unwrap_err().to_string().contains(code));
    }
}

#[test]
fn candidate_namespace_applies_to_entries_imports_and_groups() {
    for declaration in [
        "assumption regime.x : regime",
        "assumptions regime { regime.x }",
    ] {
        refuses_mem(LIBRARY, &format!("{CANDIDATE}\n{declaration}"), "P0343");
        let fixture = Fixture::new(LIBRARY, &format!("import helper\n{CANDIDATE}"));
        fs::write(fixture.dir.path().join("helper.plumb"), declaration).unwrap();
        fixture.refuses(&[], "P0343");
    }
}

#[test]
fn equivalent_formulas_change_the_price_but_no_scientific_field() {
    let library = r#"
role signal
def triple(z) = 3 * z
measurement datum: signal = 0 +- 1
scope frozen {
  limit price <= 1, free_parameters <= 1
  check probe: datum accept chi2 <= 1
}
"#;
    for (centre, baseline, expected) in [
        (0, "", AuditStatus::Consistent),
        (0, "baseline reference", AuditStatus::Accommodation),
        (10, "baseline reference", AuditStatus::Contradicted),
    ] {
        let library = library
            .replace("signal = 0", &format!("signal = {centre}"))
            .replace(
                "scope frozen {",
                &format!("theory reference {{ predict signal = 10 }}\nscope frozen {{ {baseline}"),
            );
        let audit = |formula| {
            audit_mem(
                &library,
                &format!("theory proposal {{ param x in [-1, 1] predict signal = {formula} }}"),
            )
        };
        let direct = audit("3 * x");
        let helper = audit("triple(x)");
        let probe = "frozen::probe";
        assert_eq!(
            direct.findings[probe].measures,
            helper.findings[probe].measures
        );
        if centre == 0 {
            assert_eq!(direct.findings[probe].measures["chi2"], "0");
        }
        let mut direct = direct.audit_summary.unwrap();
        let helper = helper.audit_summary.unwrap();
        assert_eq!(direct.status, expected);
        assert_eq!(direct.complexity.price, 2);
        assert_eq!(helper.complexity.price, 1);
        assert_eq!(direct.study_admission.status, AdmissionStatus::Rejected);
        assert_eq!(helper.study_admission.status, AdmissionStatus::WithinLimits);
        direct.study_admission = helper.study_admission.clone();
        direct.complexity = helper.complexity.clone();
        assert_eq!(direct, helper);
    }
}

#[test]
fn a_rejected_study_still_tests_the_baseline_and_respects_blockers() {
    let knob = "theory proposal extends reference { param step in [-10, 10] override predict local.h0 = H0 + step }";
    let priced = SURPLUS_LIBRARY.replace(
        "baseline reference",
        "baseline reference\n  limit price <= 0, free_parameters <= 0",
    );
    let unpriced = audit_mem(SURPLUS_LIBRARY, knob).audit_summary.unwrap();
    assert_eq!(
        unpriced.study_admission.status,
        AdmissionStatus::NotApplicable
    );
    let mut rejected = audit_mem(&priced, knob).audit_summary.unwrap();
    assert_eq!(rejected.status, AuditStatus::Accommodation);
    assert_eq!(rejected.study_admission.status, AdmissionStatus::Rejected);
    assert_eq!(rejected.study_admission.limits.len(), 2);
    assert!(
        rejected
            .study_admission
            .limits
            .iter()
            .all(StudyLimit::exceeded)
    );
    rejected.study_admission = unpriced.study_admission.clone();
    assert_eq!(rejected, unpriced);

    let open = priced.replace(
        "scope frozen {",
        "scope frozen { open unknown \"No observation\"",
    );
    let partial = audit_mem(&open, knob).audit_summary.unwrap();
    assert_eq!(partial.status, AuditStatus::Incomplete);
    assert_eq!(
        partial.predictive_surplus.status,
        SurplusStatus::NotAssessed
    );
    assert_eq!(partial.study_admission.status, AdmissionStatus::Rejected);
    assert!(partial.accommodation.is_none());
    assert!(
        !partial
            .secondary_statuses
            .contains(&AuditStatus::Unaffected)
    );
}

#[test]
fn audit_denies_study_limits_separately_and_preserves_receipts() {
    for (price, free, denied) in [(1, 1, "price_exceeded"), (2, 0, "free_parameters_exceeded")] {
        let fixture = Fixture::new(
            &format!(
                "role signal\nmeasurement datum: signal = 0 +- 1\nscope frozen {{ limit price <= {price}, free_parameters <= {free}\n check probe: datum accept chi2 <= 1 }}"
            ),
            "theory proposal { param x in [-1,1] predict signal = 3 * x }",
        );
        let normal = fixture.report(&[]);
        for filter in [
            "price_exceeded",
            "free_parameters_exceeded",
            "unaffected",
            "policy_rejected",
        ] {
            let out = fixture.audit(&["--json", "--deny", filter]);
            assert_eq!(
                out.status.code(),
                Some(i32::from(filter == denied || filter == "policy_rejected")),
                "{out:?}"
            );
            assert_eq!(
                serde_json::from_slice::<Report>(&out.stdout).unwrap(),
                normal
            );
        }
        let dir = fixture.dir.path().join("attempt");
        let out = fixture.audit(&["--deny", "policy_rejected", "--out", dir.to_str().unwrap()]);
        assert_eq!(out.status.code(), Some(1));
        let receipt = plumb::runner::load_receipt(&dir.join("receipt.json")).unwrap();
        assert_eq!(receipt.body.audit_summary, normal.audit_summary);
        assert!(super::receipts::receipt_matches_schema(
            &serde_json::to_value(receipt).unwrap()
        ));
        for text in [
            String::from_utf8(out.stdout).unwrap(),
            fs::read_to_string(dir.join("report.md")).unwrap(),
        ] {
            assert!(
                text.contains("rejected") && text.contains("actual=") && text.contains("exceeded"),
                "{text}"
            );
        }
    }
}

#[test]
fn complexity_and_identifiability_follow_the_candidate_and_evaluated_scope() {
    use plumb::domain::{AuditStatus, NextAction};
    let lib = r#"
assumption baseline.premise : regime
role demo : Dimensionless
measurement data : demo = 0 +- 1 {}
theory reference {
  assume baseline.premise
  predict demo = 0
}
scope frozen {
  baseline reference
  check agreement: data accept chi2 <= 4
}"#;
    let candidate = r#"
assumption regime.cand.new : regime
def shift(x) = 0.25 * x + 0.5 - 1 / 2
theory proposal {
  param x in [-1, 1]
  assume regime.cand.new
  predict demo = shift(x)
}"#;
    let summary = |lib: &str, source: &str| audit_mem(lib, source).audit_summary.unwrap();
    let simple = summary(lib, candidate);
    assert_eq!(
        (simple.status, simple.next_action),
        (AuditStatus::Consistent, NextAction::ReviewAssumptions)
    );
    assert_eq!(simple.complexity.free_parameters, 1);
    assert_eq!(simple.complexity.numeric_literals, 1);
    assert_eq!(simple.complexity.dropped_assumptions, 1);
    assert_eq!(simple.complexity.candidate_assumptions, 1);
    assert_eq!(simple.complexity.price, 3);
    let conflict = summary(
        &lib.replace("data : demo = 0", "data : demo = 100"),
        candidate,
    );
    assert_eq!(
        (conflict.status, conflict.next_action),
        (AuditStatus::Contradicted, NextAction::ReviewConflict)
    );
    let limited = summary(
        &lib.replace(
            "baseline reference",
            "baseline reference\n  limit price <= 2",
        ),
        candidate,
    );
    assert_eq!(limited.status, simple.status);
    assert_eq!(limited.next_action, simple.next_action);
    assert_eq!(limited.study_admission.status, AdmissionStatus::Rejected);
    assert_eq!(
        limited.study_admission.limits,
        [StudyLimit {
            scope: "frozen".into(),
            metric: LimitMetric::Price,
            maximum: 2,
            actual: 3
        }]
    );
    let unused = summary(
        &lib.replace("baseline reference", "limit free_parameters <= 1"),
        &candidate.replace(
            "  param x in",
            "  param fudge in [-1, 1]\n  param fixed in [2, 1 + 1]\n  param x in",
        ),
    );
    assert_eq!(unused.complexity.free_parameters, 2);
    assert_eq!(unused.status, AuditStatus::Unaffected);
    assert_eq!(unused.unused_parameters, ["fudge"]);
    assert_eq!(unused.tested_domain.singletons["fixed"], "2");
    assert_eq!(unused.tested_domain.unprobed, ["fudge"]);
    assert_eq!(unused.empirical, EmpiricalResult::Agreement);
    assert!(unused.non_identifiable.is_empty());
    assert_eq!(unused.study_admission.status, AdmissionStatus::Rejected);
    assert_eq!(
        unused.study_admission.limits,
        [StudyLimit {
            scope: "frozen".into(),
            metric: LimitMetric::FreeParameters,
            maximum: 1,
            actual: 2
        }]
    );
}

#[test]
fn verified_mathematical_premises_reach_conditioned_audit_blocks() {
    let lib = LIBRARY
        .replace(
            "calibration.reviewed : regime",
            "calibration.reviewed : mathematical\n  states 1 == 1",
        )
        .replace(
            "claim identity : 1 == 1\n",
            "claim identity : 1 == 1\n  discharges calibration.reviewed\n",
        );
    let candidate = CANDIDATE.replace("assuming calibration.reviewed", "predict cosmo.ruler = x");
    let missing = LIBRARY.replace(": regime", ": mathematical");
    assert_eq!(
        reason(&audit_mem(&missing, &candidate).findings["frozen::distant"]),
        RefusalReason::IncompatibleConditioning
    );
    let report = audit_mem(&lib, &candidate);
    for id in ["frozen::distant", "frozen::global_joint"] {
        let f = &report.findings[id];
        assert_eq!(f.disposition.class_key(), "compared");
        let proof = f.assumptions.assumptions["calibration.reviewed"]
            .discharged_by
            .as_ref()
            .unwrap();
        assert_eq!(
            (proof.claim.as_str(), proof.checker.as_str()),
            ("identity", "exact_rational")
        );
    }
    for kind in ["ontology", "calibration", "regime", "numerical"] {
        let library = format!(
            "assumption other.reviewed : {kind}\n{}",
            lib.replace(
                "conditioned on standard requires calibration.reviewed",
                "conditioned on standard requires calibration.reviewed, other.reviewed",
            )
        );
        let proposal = candidate.replace(
            "predict cosmo.ruler = x",
            "predict cosmo.ruler = x assuming other.reviewed",
        );
        let report = audit_mem(&library, &proposal);
        assert!(matches!(&report.findings["frozen::distant"].disposition,
            Disposition::Blocked { reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(req), .. } if req == "other.reviewed"));
    }
    let report = audit_mem(&lib.replace("1 == 1", "1 == 2"), &candidate);
    assert_eq!(
        reason(&report.findings["frozen::distant"]),
        RefusalReason::BlockedByUpstream
    );
}

#[test]
fn partially_covered_scope_reports_incomplete_not_unaffected() {
    use plumb::domain::{AuditStatus, NextAction};
    let lib = r#"
assumption cond.early : ontology
role early : Dimensionless
role late : Dimensionless
measurement late_obs : late = 0 +- 1 {}
inference early_obs : early = 0 +- 1 {
  conditioned on standard requires cond.early
}
scope frozen {
  check late_block: late_obs accept chi2 <= 4
  check early_block: early_obs accept chi2 <= 4
}"#;
    let candidate = r#"
theory proposal {
  param x in [-1, 1]
  param y in [-1, 1]
  predict late = x
  predict early = y
}"#;
    let summary = audit_mem(lib, candidate).audit_summary.unwrap();
    assert_eq!(summary.status, AuditStatus::Incomplete);
    assert_eq!(summary.next_action, NextAction::CheckConditioning);
    assert!(summary.unused_parameters.is_empty());

    let lib_unconditioned = r#"
role early : Dimensionless
role late : Dimensionless
measurement late_obs : late = 0 +- 1 {}
measurement early_obs : early = 0 +- 1 {}
scope frozen {
  check late_block: late_obs accept chi2 <= 4
  check early_block: early_obs accept chi2 <= 4
}"#;
    let missing_bridge = r#"
theory proposal {
  param x in [-1, 1]
  param y in [-1, 1]
  predict late = x
}"#;
    let missing = audit_mem(lib_unconditioned, missing_bridge)
        .audit_summary
        .unwrap();
    assert_eq!(missing.status, AuditStatus::Incomplete);
    assert_eq!(missing.next_action, NextAction::ProvideBridge);
}

#[test]
fn physical_boxes_baseline_params_and_constant_bypasses_are_priced_soundly() {
    use plumb::domain::{AuditStatus, NextAction};
    let lib = r#"
assumption baseline.early : ontology
role rate : km/s/Mpc
role ratio : Dimensionless
measurement h0_obs : rate = 70 +- 5 km/s/Mpc {}
measurement om_obs : ratio = 0.3 +- 0.1 {}
theory reference {
  param H0 in [60, 80] km/s/Mpc
  param Omega_m in [0.1, 0.5]
  assume baseline.early
  def h_rate() = H0
  predict rate = h_rate()
  predict ratio = Omega_m
}
scope frozen {
  baseline reference
  limit price <= 3, free_parameters <= 3
  check h0: h0_obs accept chi2 <= 4
  check om: om_obs accept chi2 <= 4
}"#;
    let summary = |source: &str| audit_mem(lib, source).audit_summary.unwrap();

    // 1-parameter extension with realistic physical box + 1 dropped baseline assumption: price = 2.
    let rd_like = r#"
assumption ontology.cand.early : ontology
theory proposal extends reference {
  param eps in [0, 0.1]
  assume ontology.cand.early
  override def h_rate() = (1 - eps) * H0
}"#;
    let ok = summary(rd_like);
    assert_eq!(
        (ok.status, ok.next_action),
        (AuditStatus::Consistent, NextAction::ReviewAssumptions)
    );
    assert_eq!(ok.complexity.free_parameters, 1);
    assert_eq!(ok.complexity.numeric_literals, 0);
    assert_eq!(ok.complexity.dropped_assumptions, 1);
    assert_eq!(ok.complexity.price, 2);

    // Point-pinned degenerate box charges 1 literal (not 2, not 0) and 0 free parameters.
    let pinned = summary(
        r#"
theory proposal extends reference {
  param k in [73.04, 73.04]
  override def h_rate() = k * H0
}"#,
    );
    assert_eq!(pinned.complexity.free_parameters, 0);
    assert_eq!(pinned.complexity.numeric_literals, 1);

    // Symmetric -2 and -0.5 stay structural (0 literal cost).
    let symmetric = summary(
        r#"
theory proposal extends reference {
  override def h_rate() = (1 + Omega_m)^-2 * (-0.5) * (-2) * H0
}"#,
    );
    assert_eq!(symmetric.complexity.numeric_literals, 0);

    // Constant-expression and normal-form bypasses cannot forge arbitrary numbers or unit ratios for free.
    for (label, body) in [
        ("rational_build", "((1 + 1 + 1) / (2 * 2)) * H0"),
        ("chained_div", "(1 / 2 / 2) * H0"),
        ("add_spine", "((Omega_m + 1) + 1 + 1) * H0"),
        ("mul_spine", "(Omega_m * 2 * 2 * 2) * H0"),
        ("unit_ratio", "(1 Mpc / 1 km) * H0"),
        ("dim_literal", "H0 + 1 km/s/Mpc"),
        ("exp_cancelled", "H0 * exp(Omega_m - Omega_m + 1 / 2)"),
        ("ratio_cancelled", "H0 * (Omega_m / Omega_m + 1 / 2)"),
        (
            "let_dyadic",
            "let h = H0 / 2 in let q = h / 2 in H0 + q / 2",
        ),
        ("nested_dyadic", "(H0 + H0 / 2) / 2 + H0 / 2"),
        ("self_half_sum", "H0 + H0 / 2"),
        ("pi_triple", "(pi + pi + pi) * H0"),
    ] {
        let src =
            format!("theory proposal extends reference {{\n  override def h_rate() = {body}\n}}");
        let got = summary(&src);
        assert!(
            got.complexity.numeric_literals >= 1,
            "{label} bypass must charge at least 1 numeric literal: {got:?}"
        );
    }

    // Splitting arithmetic across 0-arg candidate defs is still folded and charged.
    let split_defs = summary(
        r#"
def two = 1 + 1
def three = two + 1
theory proposal extends reference {
  override def h_rate() = three * H0
}"#,
    );
    assert_eq!(split_defs.complexity.numeric_literals, 1);

    // High integer binomial powers charge only the exponent literal, not expanded binomial coefficients.
    for (label, body, expected) in [
        ("binom_4", "(1 + Omega_m)^4 * H0", 1),
        ("binom_6", "(1 + Omega_m)^6 * H0", 1),
        (
            "binom_3_and_4",
            "((1 + Omega_m)^3 + (1 + Omega_m)^4) * H0",
            2,
        ),
    ] {
        let src =
            format!("theory proposal extends reference {{\n  override def h_rate() = {body}\n}}");
        let got = summary(&src);
        assert_eq!(
            got.complexity.numeric_literals, expected,
            "{label} should charge {expected} literal(s), got {got:?}"
        );
    }

    // Calling a library function on purely constant arguments cannot forge numbers for free.
    let lib_with_helper = format!("def lib_bump(a : Dimensionless) = 1 + a\n{lib}");
    let const_lib_call = audit_mem(
        &lib_with_helper,
        r#"
theory proposal extends reference {
  override def h_rate() = lib_bump(lib_bump(lib_bump(1))) * H0
}"#,
    )
    .audit_summary
    .unwrap();
    assert!(
        const_lib_call.complexity.numeric_literals >= 1,
        "constant-argument library call must be charged: {const_lib_call:?}"
    );
}

#[test]
fn angle_units_price_only_the_literals_they_scale() {
    let lib = r#"
role tilt : Dimensionless
measurement tilt_obs : tilt = 0.5 +- 0.1 {}
theory reference {
  param a in [0, 1]
  def f() = a
  predict tilt = f()
}
scope frozen {
  baseline reference
  limit price <= 9, free_parameters <= 3
  check t: tilt_obs accept chi2 <= 4
}"#;
    // The pi of 1 deg = pi/180 rad and 1 arcsec = pi/648000 rad is unit normalization, while a
    // tuned rational multiple of it, such as 37 deg = 37/180 pi rad, stays charged.
    for (body, expected) in [
        ("sin(a * 37 deg)", 1),
        ("sin(a * 37 arcsec)", 1),
        ("sin(a * 37 deg) + sin(a * 41 deg)", 2),
        ("sin(a * 37 deg) + cos(a * 37 arcsec)", 2),
        ("a * (37 deg / 1 rad)", 1),
        ("a * (37 deg / 1 rad) + a * (41 deg / 1 rad)", 2),
        ("(180 deg / 1 rad)^137", 1),
        ("a * (180 deg / 1 rad)^137", 1),
    ] {
        let candidate =
            format!("theory proposal extends reference {{\n  override def f() = {body}\n}}");
        let summary = audit_mem(lib, &candidate).audit_summary.unwrap();
        assert_eq!(summary.complexity.numeric_literals, expected, "{body}");
    }
}

#[test]
fn semantic_unused_parameters_catch_cancelled_knobs() {
    use plumb::domain::{AuditStatus, NextAction};
    let lib = r#"
role demo : Dimensionless
measurement data : demo = 0 +- 1 {}
scope frozen {
  check agreement: data accept chi2 <= 4
}"#;
    for expr in [
        "x + 0 * fudge",
        "x + fudge - fudge",
        "x + 0 * sin(fudge * 1 rad)",
        "x + integral(u in range(0, 1), 0 * fudge)",
        "if fudge > 0 then x else x",
    ] {
        let candidate = format!(
            "theory proposal {{\n  param x in [-1, 1]\n  param fudge in [-5, 5]\n  predict demo = {expr}\n}}"
        );
        let summary = audit_mem(lib, &candidate).audit_summary.unwrap();
        assert_eq!(summary.unused_parameters, ["fudge"], "{expr}");
        assert_eq!(summary.empirical, EmpiricalResult::Agreement, "{expr}");
        assert!(summary.non_identifiable.is_empty());
        assert_eq!(summary.status, AuditStatus::Unaffected, "{expr}");
        assert_eq!(summary.next_action, NextAction::ReduceFreedom, "{expr}");
    }
}

#[test]
fn candidate_to_candidate_extends_preserves_scope_allowed_grants() {
    use plumb::domain::{AuditStatus, NextAction};
    let lib = r#"
assumption calibration.allowed : regime
role demo : Dimensionless
inference obs : demo = 0 +- 1 {
  conditioned on standard requires calibration.allowed
}
scope frozen {
  allow calibration.allowed
  check agreement: obs accept chi2 <= 4
}"#;
    let candidate = r#"
theory cand_base {
  param x in [-1, 1]
  assume calibration.allowed
  predict demo = x
}
theory proposal extends cand_base {}"#;
    let summary = audit_mem(lib, candidate).audit_summary.unwrap();
    assert_eq!(
        (summary.status, summary.next_action),
        (AuditStatus::Consistent, NextAction::ReviewAssumptions)
    );

    // Explicitly `allow`ed grant on candidate theory also satisfies a downstream `rule ... requires`.
    let rule_lib = r#"
assumption calibration.allowed : regime
role raw : Dimensionless
role derived_role : Dimensionless
rule lift : (raw) -> derived_role
  requires calibration.allowed
  = raw
measurement obs : derived_role = 0 +- 1 {}
scope frozen {
  allow calibration.allowed
  check agreement: obs accept chi2 <= 4
}"#;
    let rule_cand = r#"
theory proposal {
  param x in [-1, 1]
  assume calibration.allowed
  predict raw = x
}"#;
    let rule_summary = audit_mem(rule_lib, rule_cand).audit_summary.unwrap();
    assert_eq!(
        (rule_summary.status, rule_summary.next_action),
        (AuditStatus::Consistent, NextAction::ReviewAssumptions)
    );
}

#[test]
fn joint_excluded_maps_to_incomplete_and_renders_snake_case_and_markdown() {
    use plumb::domain::NextAction;
    use plumb::report::render_terminal_summary;
    use plumb::runner::{load_receipt, run_audit};
    use serde_json::{Value, json};

    let lib = r#"
role a : Dimensionless
role b : Dimensionless
role c : Dimensionless
role d : Dimensionless
role missing : Dimensionless
measurement base_m : a = 0 +- 1 {}
measurement other_m : b = 0 +- 1 {}
inference derived_m : c = 0 +- 1 {
  derived from base_m
}
inference another_m : d = 0 +- 1 {
  derived from base_m
}
measurement unpredicted_m : missing = 0 +- 1 {}
scope frozen {
  check ba: base_m accept chi2 <= 4
  check z_alias: derived_m accept chi2 <= 4
  check bb: other_m accept chi2 <= 4
  check a_alias: another_m accept chi2 <= 4
}"#;
    let candidate = r#"
theory proposal {
  param x in [-10, 10]
  predict a = x
  predict b = x
  predict c = x
  predict d = x
}"#;
    let audit = |library: &str| {
        let fixture = Fixture::new(library, candidate);
        let out = fixture.dir.path().join("attempt");
        let run = run_audit(
            &fixture.target,
            AuditSelection {
                theory: Some("proposal"),
                scope: Some("frozen"),
                witness: None,
            },
            RunOptions {
                std_root: Some(&fixture.std),
                out_dir: Some(&out),
                ..RunOptions::default()
            },
        )
        .unwrap();
        let path = out.join("receipt.json");
        let json: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
        assert!(super::receipts::receipt_matches_schema(&json));
        assert_eq!(load_receipt(&path).unwrap(), run.receipt);
        let md = fs::read_to_string(out.join("report.md")).unwrap();
        (run, json, md)
    };

    let (clean, json, md) = audit(&lib.replace("  derived from base_m\n", ""));
    assert_eq!(
        clean.report.audit_summary.unwrap().status,
        AuditStatus::Consistent
    );
    assert!(clean.receipt.body.coverage.joint_excluded.is_empty());
    assert!(json["body"]["coverage"].get("joint_excluded").is_none());
    assert!(!render_terminal_summary(&clean.receipt.body).contains("joint_excl"));
    assert!(!md.contains("joint_excluded"));
    assert!(!md.contains("Joint Excluded"));

    let blocked = lib.replace(
        "scope frozen {",
        "scope frozen {\n  check blocked: unpredicted_m accept chi2 <= 4\n  open unknown \"No observation\"",
    );
    let conflicting = lib.replace("other_m : b = 0", "other_m : b = 8");
    for (library, status, next_action, incomplete) in [
        (lib, AuditStatus::Incomplete, NextAction::ResolveOverlap, 0),
        (
            &blocked,
            AuditStatus::Incomplete,
            NextAction::ProvideBridge,
            2,
        ),
        (
            &conflicting,
            AuditStatus::Contradicted,
            NextAction::ReviewConflict,
            0,
        ),
    ] {
        let (run, json, md) = audit(library);
        let summary = run.report.audit_summary.as_ref().unwrap();
        assert_eq!(summary.status, status);
        assert_eq!(summary.next_action, next_action);
        assert_eq!(summary.coverage, ScopeCoverage::Incomplete);
        assert!(summary.tested_domain.witness_obligation.is_none());
        assert_eq!(
            summary.empirical,
            if status == AuditStatus::Contradicted {
                EmpiricalResult::Conflict
            } else {
                EmpiricalResult::Undetermined
            }
        );
        let coverage = &run.receipt.body.coverage;
        let excluded = ["frozen::z_alias", "frozen::a_alias"];
        assert_eq!(coverage.joint_excluded, excluded);
        assert_eq!(coverage.incomplete, Some(incomplete));
        assert_eq!(json["body"]["coverage"]["joint_excluded"], json!(excluded));
        let joint = &run.report.findings["frozen::global_joint"];
        assert_eq!(joint.measures["joint.blocks"], "frozen::ba,frozen::bb");
        let reasons = joint.measures["joint.excluded"].as_str().unwrap();
        assert!(reasons.starts_with("frozen::z_alias: "));
        assert!(reasons.contains("; frozen::a_alias: "));
        assert!(reasons.contains("base_m"));
        for id in ["frozen::ba", "frozen::bb", excluded[0], excluded[1]] {
            assert_eq!(run.report.findings[id].disposition.class_key(), "compared");
        }
        if status == AuditStatus::Contradicted {
            assert_eq!(summary.secondary_statuses, [AuditStatus::Incomplete]);
            assert_eq!(joint.disposition.class_key(), "conflict");
        } else {
            assert_eq!(joint.disposition.class_key(), "compared");
        }

        let terminal = render_terminal_summary(&run.receipt.body);
        assert!(terminal.contains(&format!(
            "audit        {}  next={}",
            status.as_str(),
            next_action.as_str()
        )));
        assert!(terminal.contains(&format!("  incomplete={incomplete}  joint_excluded=2")));
        assert!(terminal.contains("\njoint_excl   frozen::z_alias, frozen::a_alias\n"));
        assert!(!terminal.contains("Dimensionless"));
        if incomplete != 0 {
            assert_eq!(
                reason(&run.report.findings["frozen::blocked"]),
                RefusalReason::MissingBridge
            );
            assert_eq!(coverage.counts["unassessed"], 1);
            assert!(terminal.contains("\nfirst_block  frozen::blocked\n"));
        }

        let (header, coverage_section) = md.split_once("## Coverage\n").unwrap();
        assert!(header.contains("## Audit Summary"));
        assert!(header.contains(&format!("- Status: `{}`", status.as_str())));
        assert!(header.contains(&format!("- Next Action: `{}`", next_action.as_str())));
        let exclusion_line = "- Joint Excluded (2): `frozen::z_alias`, `frozen::a_alias`";
        assert!(header.contains(exclusion_line));
        let (table, _) = coverage_section.split_once("## Findings\n").unwrap();
        assert!(!table.contains("joint_excluded"));
        assert!(!table.contains(exclusion_line));
    }
}

#[test]
fn rule_requirements_use_scope_allowed_candidate_theory_grants() {
    let library = r#"
assumption reviewed : ontology
role probe.input
role probe.output
role probe.other
measurement sample: probe.output = 0 +- 1 {}
measurement other_sample: probe.other = 0 +- 1 {}
rule convert: (probe.input) -> probe.output
  requires reviewed
  = input
scope frozen {
  allow reviewed
  check sample_block: sample accept chi2 <= 1
  check other_block: other_sample accept chi2 <= 1
}
"#;
    let candidate = r#"
import std.referee (reviewed as accepted)
theory proposal {
  assume accepted
  predict probe.input = 0
  predict probe.other = 0
}
"#;
    let key = "frozen::sample_block";
    let report = audit_mem(library, candidate);
    let sample = &report.findings[key];
    assert_eq!(sample.disposition.class_key(), "compared", "{sample:?}");
    assert!(sample.bridge_id.as_deref().unwrap().contains("convert"));
    let grant = &sample.assumptions.assumptions["reviewed"];
    assert_eq!(grant.introduced_by.as_deref(), Some("candidate proposal"));

    let outside = candidate.replace("predict probe.input = 0", "predict probe.input = 2");
    let report = audit_mem(library, &outside);
    assert_eq!(report.findings[key].disposition.class_key(), "conflict");
    assert_eq!(
        report.findings["frozen::other_block"]
            .disposition
            .class_key(),
        "compared"
    );

    let external = r#"
benchmark external_input: probe.input {
  value 0
  assuming reviewed
  derived from benchmark.independent
}
"#;
    for (library, candidate, source) in [
        (
            library.replace("  allow reviewed", ""),
            candidate.to_owned(),
            "candidate proposal",
        ),
        (
            library.to_owned(),
            candidate.replace("  assume accepted", ""),
            "convert",
        ),
        (
            library.to_owned(),
            candidate.replace("  assume accepted", "").replace(
                "predict probe.other = 0",
                "predict probe.other = 0 assuming accepted",
            ),
            "convert",
        ),
        (
            format!("{library}{external}"),
            candidate
                .replace("assume accepted", "")
                .replace(
                    "reviewed as accepted)",
                    "reviewed as accepted, external_input)",
                )
                .replace(
                    "predict probe.input = 0",
                    "predict probe.input = external_input",
                ),
            "external_input",
        ),
    ] {
        let report = audit_mem(&library, &candidate);
        let blocked = &report.findings[key];
        assert_eq!(
            blocked.assumptions.assumptions["reviewed"]
                .introduced_by
                .as_deref(),
            Some(source)
        );
        let Disposition::Blocked {
            reason: RefusalReason::IncompatibleConditioning,
            blocked_by: Some(id),
            detail,
        } = &blocked.disposition
        else {
            panic!("expected the rule prerequisite to block: {blocked:?}");
        };
        assert_eq!(id, "reviewed");
        assert_eq!(
            detail.contains("the scope's `allow` policy does not list"),
            source == "candidate proposal",
            "{detail}"
        );
        assert_eq!(
            report.findings["frozen::other_block"]
                .disposition
                .class_key(),
            "compared"
        );
    }
}

#[test]
fn inherited_theory_grant_cannot_authorize_an_added_candidate_input() {
    let library = r#"
assumption reviewed: ontology
role probe.input
role probe.inherited
role probe.output
measurement sample: probe.output = 0 +- 1 {}
rule convert: (probe.input) -> probe.output requires reviewed = input
theory trusted {
  assume reviewed
  predict probe.inherited = 0
}
scope frozen { allow reviewed check sample_block: sample accept chi2 <= 1 }
"#;
    let candidate = "theory proposal extends trusted { predict probe.input = 0 }";
    let key = "frozen::sample_block";
    let result = audit_mem(library, candidate);
    assert!(matches!(&result.findings[key].disposition,
        Disposition::Blocked { reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(id), .. }
        if id == "reviewed"));
    let library = library.replace(
        "(probe.input) -> probe.output requires reviewed = input",
        "(probe.inherited) -> probe.output requires reviewed = inherited",
    );
    let result = audit_mem(&library, candidate);
    assert_eq!(result.findings[key].disposition.class_key(), "compared");
}

mod surplus;

const SURPLUS_LIBRARY: &str = r#"
assumption calibration.sn_universality : calibration
role local.h0 : Dimensionless
role early.h0 : Dimensionless
role late.shape : Dimensionless
measurement ladder : local.h0 = 73 +- 1 assuming calibration.sn_universality
measurement cmb : early.h0 = 67 +- 0.5 {}
measurement bao : late.shape = 0 +- 1 {}
theory reference {
  param H0 in [60, 80]
  predict local.h0 = H0
  predict early.h0 = H0
  predict late.shape = 0
}
scope frozen {
  baseline reference
  check ladder_block: ladder accept chi2 <= 4
  check cmb_block: cmb accept chi2 <= 4
  check bao_block: bao accept chi2 <= 4
}"#;

#[test]
fn predictive_surplus_separates_accommodation_from_consistent() {
    use plumb::domain::{AuditStatus, NextAction};
    let summary = |lib: &str, source: &str| audit_mem(lib, source).audit_summary.unwrap();
    let knob = "theory proposal extends reference {\n  param step in [-10, 10]\n  override predict local.h0 = H0 + step\n}";

    // Accommodation: the step only reads an observation of the baseline's conflict core.
    let flagged = summary(SURPLUS_LIBRARY, knob);
    assert_eq!(
        (flagged.status, flagged.next_action),
        (AuditStatus::Accommodation, NextAction::ReduceFreedom)
    );
    assert_eq!(flagged.empirical, EmpiricalResult::Agreement);
    assert_eq!(
        flagged.predictive_surplus.status,
        SurplusStatus::Accommodation
    );
    let assessment = &flagged.predictive_surplus.baselines["reference"];
    assert_eq!(assessment.status, SurplusStatus::Accommodation);
    assert_eq!(assessment.readers["step"], ["ladder".to_owned()].into());
    assert_eq!(
        assessment.conflict_core,
        ["cmb".to_owned(), "ladder".to_owned()].into()
    );
    assert!(assessment.possible_core.is_empty());
    assert!(assessment.inconclusive_parameters.is_empty());
    assert!(assessment.unverified_observations.is_empty());
    let accommodation = flagged.accommodation.unwrap();
    assert_eq!(accommodation.parameters, ["step"]);
    assert_eq!(accommodation.conflict_core, ["cmb", "ladder"]);
    assert_eq!(
        accommodation.relabeled_assumptions,
        ["calibration.sn_universality"]
    );

    // Pass: the same step also moves an observation outside the conflict core.
    let surplus = summary(
        SURPLUS_LIBRARY,
        &knob.replace("\n}", "\n  override predict late.shape = step / 6\n}"),
    );
    assert_eq!(
        (surplus.status, surplus.next_action),
        (AuditStatus::Consistent, NextAction::ReviewAssumptions)
    );
    assert_eq!(surplus.empirical, EmpiricalResult::Agreement);
    assert_eq!(
        surplus.predictive_surplus.status,
        SurplusStatus::OutsideCore
    );
    assert_eq!(
        surplus.predictive_surplus.baselines["reference"].readers["step"],
        ["bao".to_owned(), "ladder".to_owned()].into()
    );
    assert!(surplus.accommodation.is_none());

    // Without a conflicting baseline there is no core for a knob to relabel.
    for (lib, expected) in [
        (
            SURPLUS_LIBRARY.replace("73 +- 1", "67 +- 1"),
            SurplusStatus::NoBaselineConflict,
        ),
        (
            SURPLUS_LIBRARY.replace("  baseline reference\n", ""),
            SurplusStatus::NoBaseline,
        ),
    ] {
        let plain = summary(&lib, knob);
        assert_eq!(plain.predictive_surplus.status, expected);
        assert_eq!(plain.empirical, EmpiricalResult::Agreement);
        assert_eq!(plain.status, AuditStatus::Consistent, "{lib}");
        assert!(plain.accommodation.is_none());
    }
    // A narrower box cannot absorb the discrepancy.
    let narrow = summary(SURPLUS_LIBRARY, &knob.replace("[-10, 10]", "[-1, 1]"));
    assert_eq!(narrow.status, AuditStatus::Contradicted);
    assert_eq!(narrow.predictive_surplus.status, SurplusStatus::NotAssessed);
    assert!(narrow.predictive_surplus.baselines.is_empty());
    assert!(narrow.accommodation.is_none());
    // Malformed candidates are refused before any gate runs.
    refuses_mem(
        SURPLUS_LIBRARY,
        &format!("{knob}\nmeasurement fake : late.shape = 0 +- 1"),
        "P0342",
    );
}

#[test]
fn a_dense_baseline_conflict_does_not_establish_bystander_core_membership() {
    use plumb::domain::AuditStatus;
    let library = r#"
role a
role b
artifact ax: Axes from "axis.json"
measurement problem: a = 2 +- 1
measurement bystander: Vector[ax, Dimensionless] { value 0 noise gaussian(sigma = 1) }
theory reference { predict a = 0 predict b = 0 }
scope frozen { baseline reference check network: problem, bystander accept chi2 <= 1 }
"#;
    let candidate = "theory proposal extends reference { param k in [-1,1] override predict a = 2 override predict b = k }";
    // At the baseline, problem contributes 4 and every bystander residual is zero.
    // The dense check certifies the block conflict without identifying a minimal core.
    let f = Fixture::new("", candidate);
    fs::write(f.std.join("referee.plumb"), library).unwrap();
    let axis = serde_json::json!({"schema_version":"plumb.axis_manifest/v1","id":"axis",
        "items": (0..65).map(|i| serde_json::json!({"id":i.to_string(),"role":"b","coordinate":"","unit":"1"})).collect::<Vec<_>>()});
    fs::write(f.std.join("axis.json"), axis.to_string()).unwrap();
    lock_dir(&f.std).unwrap();
    let r = f.report(&[]);
    assert_eq!(
        r.findings["frozen::network"].disposition.class_key(),
        "compared"
    );
    let summary = r.audit_summary.unwrap();
    assert_eq!(summary.status, AuditStatus::Unresolved);
    assert_eq!(summary.empirical, EmpiricalResult::Agreement);
    assert_eq!(
        summary.predictive_surplus.status,
        SurplusStatus::Inconclusive
    );
    let baseline = &summary.predictive_surplus.baselines["reference"];
    assert!(baseline.possible_core.contains("bystander"));
    assert!(!baseline.conflict_core.contains("bystander"));
    assert!(baseline.inconclusive_parameters.contains("k"));
    assert!(summary.accommodation.is_none());
}

const TIERED_LIBRARY: &str = r#"
assumption ontology.lcdm_early : ontology
role cosmo.rd : Dimensionless
role cosmo.theta : Dimensionless
role late.h : Dimensionless
inference rd_planck : cosmo.rd = 147 +- 1 {
  conditioned on lcdm_fit requires ontology.lcdm_early
}
catalogue sources: "Source catalogue"
release survey: "Deep survey" objects sources
inference source_sample : cosmo.theta { derived from survey, benchmark.deep_field }
measurement cmb_early : cosmo.theta = 1 +- 0.01 {
  derived from source_sample
  supersedes rd_planck when not ontology.lcdm_early
}
measurement late : late.h = 0 +- 1 {}
theory lcdm {
  param rd in [140, 155]
  assume ontology.lcdm_early
  predict cosmo.rd = rd
  predict cosmo.theta = rd / 147
  predict late.h = 0
}
scope frozen {
  baseline lcdm
  check rd_block: rd_planck accept chi2 <= 4
  check late_block: late accept chi2 <= 4
}"#;

const NON_LCDM: &str = r#"
theory proposal {
  param rd in [140, 155]
  predict cosmo.rd = rd
  predict cosmo.theta = rd / 147
  predict late.h = 0
}"#;

#[test]
fn supersedes_routes_a_dropped_premise_to_the_deeper_tier() {
    use plumb::domain::{AuditStatus, NextAction};
    let routed = "rd_planck -> cmb_early when not ontology.lcdm_early";

    // Pass: the compressed summary is replaced by the observation that supersedes it.
    let report = audit_mem(TIERED_LIBRARY, NON_LCDM);
    let finding = &report.findings["frozen::rd_block"];
    assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
    assert_eq!(finding.measures["supersession"], routed);
    assert!(!finding.assumptions.contains("ontology.lcdm_early"));
    let joint = &report.findings["frozen::global_joint"];
    assert_eq!(joint.disposition.class_key(), "compared", "{joint:?}");
    let deep = serde_json::json!({
        "name": "cmb_early", "symbol": "std.referee.cmb_early",
        "lineage": {
            "origins": ["std.referee.source_sample"], "tags": ["benchmark.deep_field"],
            "releases": {"std.referee.survey": null}, "objects": {"std.referee.sources": null}
        }
    });
    assert_eq!(
        serde_json::to_value(&finding.observed).unwrap(),
        serde_json::json!([deep])
    );
    assert_eq!(joint.observed[0], finding.observed[0]);
    assert_eq!(joint.observed[1].name, "late");
    let summary = report.audit_summary.unwrap();
    assert_eq!(
        (summary.status, summary.next_action),
        (AuditStatus::Consistent, NextAction::ReviewAssumptions)
    );
    assert!(summary.unsatisfied_conditioning.is_empty());
    assert_eq!(summary.complexity.dropped_assumptions, 1);
    // A candidate that keeps the premise faces the summary itself.
    let lcdm = audit_mem(TIERED_LIBRARY, "theory proposal extends lcdm {}");
    assert!(
        !lcdm.findings["frozen::rd_block"]
            .measures
            .contains_key("supersession")
    );

    // Conflict: the summary alone would pass, but the deeper tier retires the candidate.
    let report = audit_mem(TIERED_LIBRARY, &NON_LCDM.replace("rd / 147", "rd / 100"));
    let finding = &report.findings["frozen::rd_block"];
    assert_eq!(finding.disposition.class_key(), "conflict", "{finding:?}");
    assert_eq!(finding.measures["supersession"], routed);
    assert_eq!(serde_json::to_value(&finding.observed[0]).unwrap(), deep);
    let summary = report.audit_summary.unwrap();
    assert_eq!(
        (summary.status, summary.next_action),
        (AuditStatus::Contradicted, NextAction::ReviewConflict)
    );

    // Incomplete: with no superseding observation the dropped premise is reported, not excused.
    let flat = TIERED_LIBRARY.replace("  supersedes rd_planck when not ontology.lcdm_early\n", "");
    let report = audit_mem(&flat, NON_LCDM);
    assert!(matches!(&report.findings["frozen::rd_block"].disposition,
        Disposition::Blocked { reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(req), .. } if req == "ontology.lcdm_early"));
    assert_eq!(
        serde_json::to_value(&report.findings["frozen::rd_block"].observed).unwrap(),
        serde_json::json!([{
            "name": "rd_planck", "symbol": "std.referee.rd_planck",
            "lineage": {"origins": [], "tags": [], "releases": {}, "objects": {}}
        }])
    );
    let summary = report.audit_summary.unwrap();
    assert_eq!(
        (summary.status, summary.next_action),
        (AuditStatus::Incomplete, NextAction::CheckConditioning)
    );
    assert_eq!(summary.unsatisfied_conditioning, ["ontology.lcdm_early"]);

    // Refusal: a candidate cannot declare the observation that would supersede the summary.
    refuses_mem(
        &flat,
        &format!(
            "{NON_LCDM}\nmeasurement cand_cmb : cosmo.theta = 1 +- 1 {{\n  supersedes rd_planck when not ontology.lcdm_early\n}}"
        ),
        "P0342",
    );
    // The referee cannot name a requirement the summary does not carry.
    refuses_mem(
        &format!(
            "assumption regime.other : regime\n{}",
            TIERED_LIBRARY.replace("when not ontology.lcdm_early", "when not regime.other")
        ),
        NON_LCDM,
        "P0323",
    );
}

#[test]
fn reference_coordinates_and_parameters_measured_by_another_scope_are_not_cancelled_knobs() {
    use plumb::domain::AuditStatus;
    let lib = r#"
role a
role b
measurement m : a = 0 +- 1 {}
measurement n : b = 0 +- 1 {}
theory reference {
  param background in [0,1]
  predict a = 0
}
scope frozen {
  baseline reference
  check local: m accept chi2 <= 1
}
scope other {
  baseline reference
  check distant: n accept chi2 <= 1
}"#;
    let candidate =
        "theory proposal extends reference {\n  param shift in [0,1]\n  predict b = shift\n}";
    for (value, status) in [
        ("0", AuditStatus::Consistent),
        ("2", AuditStatus::Contradicted),
    ] {
        let lib = lib.replace("predict a = 0", &format!("predict a = {value}"));
        let s = audit_mem(&lib, candidate).audit_summary.unwrap();
        assert_eq!(s.status, status);
        assert!(s.unused_parameters.is_empty());
        if status == AuditStatus::Consistent {
            assert_eq!(s.predictive_surplus.status, SurplusStatus::NoActiveReaders);
            assert!(s.predictive_surplus.baselines["reference"].readers["shift"].is_empty());
        }
    }
    let missing = lib.replace("predict a = 0", "");
    assert_eq!(
        audit_mem(&missing, candidate).audit_summary.unwrap().status,
        AuditStatus::Incomplete
    );
}

#[test]
fn supersession_keeps_a_summary_whose_own_role_grants_the_premise() {
    use plumb::domain::AuditStatus;
    let lib = r#"
assumption regime.fit: regime
role a
role b
role deeper
inference first: a = 0 +- 1 { conditioned on compression requires regime.fit }
inference second: b = 0 +- 1 { conditioned on compression requires regime.fit }
measurement raw: deeper = 0 +- 1 {
  supersedes first when not regime.fit
  supersedes second when not regime.fit
}
theory reference { predict a = 10 assuming regime.fit }
scope frozen { check joint: first, second accept chi2 <= 1 }
"#;
    let candidate = "theory proposal extends reference { predict b = 0\n predict deeper = 0 }";
    for (value, expected) in [
        ("10", AuditStatus::Contradicted),
        ("0", AuditStatus::Consistent),
    ] {
        let report = audit_mem(
            &lib.replace("predict a = 10", &format!("predict a = {value}")),
            candidate,
        );
        assert_eq!(report.audit_summary.unwrap().status, expected);
        assert_eq!(
            report.findings["frozen::joint"].measures["supersession"],
            "second -> raw when not regime.fit"
        );
    }
    let report = audit_mem(lib, &candidate.replace("predict deeper = 0", ""));
    assert_eq!(
        reason(&report.findings["frozen::joint"]),
        RefusalReason::MissingBridge
    );
}

#[test]
fn superseding_observations_require_their_own_upstream_results() {
    use plumb::domain::AuditStatus;
    let library = TIERED_LIBRARY.replace("measurement cmb_early", "assumption calib: calibration\nclaim calibrated: 1 == 1 assuming calib by exact_rational\nmeasurement cmb_early")
        .replace("  supersedes", "  derived from calibrated\n  supersedes");
    for (goal, expected) in [
        ("1 == 1", AuditStatus::Consistent),
        ("1 == 0", AuditStatus::Incomplete),
    ] {
        let lib = library.replace("1 == 1", goal);
        let routed = audit_mem(&lib, NON_LCDM);
        assert_eq!(routed.audit_summary.unwrap().status, expected);
        let f = &routed.findings["frozen::rd_block"];
        assert!(f.assumptions.contains("calib"));
        if expected == AuditStatus::Incomplete {
            assert!(
                matches!(&f.disposition, Disposition::Blocked {
                reason: RefusalReason::BlockedByUpstream, blocked_by: Some(name), .. } if name == "calibrated"),
                "{f:?}"
            );
        }
        let unrouted = audit_mem(&lib, "theory proposal extends lcdm {}");
        assert_eq!(
            unrouted.audit_summary.unwrap().status,
            AuditStatus::Consistent
        );
        assert!(
            !unrouted.findings["frozen::rd_block"]
                .assumptions
                .contains("calib")
        );
    }
}

const MIXED_LIBRARY: &str = r#"
role demo.lag : Dimensionless
role demo.other : Dimensionless
role demo.missing : Dimensionless
assumption stat.g : statistical
measurement lagged : demo.lag {
  value 0
  bounded source: abs(delta) <= 2 along 1
  noise gaussian(sigma = 1) assuming stat.g
}
measurement other : demo.other = 0 +- 1 assuming stat.g
measurement absent : demo.missing = 0 +- 1 assuming stat.g
claim undecided : exp(1) > 2
  by exact_rational
scope frozen {
  check lag_block: lagged accept chi2 <= 4
  check other_block: other accept chi2 <= 4
  check missing_block: absent accept chi2 <= 4
  check undecided
}
"#;

#[test]
fn secondary_statuses_keep_what_the_primary_status_masks() {
    use plumb::domain::{AuditStatus, NextAction};
    let candidate = |lag: &str, other: &str| {
        format!(
            "theory proposal {{\n  predict demo.lag = {lag}\n  predict demo.other = {other}\n}}\n"
        )
    };
    let library = |blocks: &[&str]| {
        blocks.iter().fold(MIXED_LIBRARY.to_string(), |lib, block| {
            lib.replace(&format!("  {block}\n"), "")
        })
    };
    let summary = |lib: &str, lag: &str, other: &str| {
        let report = audit_mem(lib, &candidate(lag, other));
        let json = serde_json::to_value(&report).unwrap();
        (report.audit_summary.unwrap(), json["audit_summary"].clone())
    };

    // Incomplete masks both the unresolved claim and the systematics-limited block.
    let (mixed, json) = summary(&library(&[]), "3", "0");
    assert_eq!(mixed.status, AuditStatus::Incomplete);
    assert_eq!(mixed.coverage, ScopeCoverage::Incomplete);
    assert_eq!(mixed.empirical, EmpiricalResult::Undetermined);
    assert!(mixed.uncertainty.unresolved.contains_key("undecided"));
    assert!(
        mixed
            .uncertainty
            .systematics_limited
            .contains_key("frozen::lag_block")
    );
    assert!(mixed.tested_domain.witness_obligation.is_none());
    assert_eq!(mixed.next_action, NextAction::ProvideBridge);
    assert_eq!(
        mixed.secondary_statuses,
        [AuditStatus::Unresolved, AuditStatus::SystematicsLimited]
    );
    assert_eq!(
        json["secondary_statuses"],
        serde_json::json!(["unresolved", "systematics_limited"])
    );

    // Incomplete and systematics-limited, without the claim.
    let (limited, _) = summary(&library(&["check undecided"]), "3", "0");
    assert_eq!(limited.status, AuditStatus::Incomplete);
    assert_eq!(
        limited.secondary_statuses,
        [AuditStatus::SystematicsLimited]
    );

    // A conflict keeps the remaining statuses as secondary.
    let (conflict, _) = summary(&library(&[]), "3", "10");
    assert_eq!(conflict.coverage, ScopeCoverage::Incomplete);
    assert_eq!(conflict.empirical, EmpiricalResult::Conflict);
    assert!(
        conflict
            .conflicts
            .iter()
            .any(|id| id == "frozen::other_block")
    );
    assert_eq!(conflict.next_action, NextAction::ReviewPoint);
    assert!(conflict.tested_domain.witness_obligation.is_none());
    let partial = Fixture::new(&library(&[]), &candidate("3", "10"));
    for filter in [
        "empirical_conflict",
        "contradicted",
        "incomplete",
        "unresolved",
        "systematics_limited",
        "undetermined",
    ] {
        let out = partial.audit(&["--deny", filter]);
        assert_eq!(
            out.status.code(),
            Some(i32::from(filter != "undetermined")),
            "{out:?}"
        );
    }
    assert_eq!(conflict.status, AuditStatus::Contradicted);
    assert_eq!(
        conflict.secondary_statuses,
        [
            AuditStatus::Incomplete,
            AuditStatus::Unresolved,
            AuditStatus::SystematicsLimited
        ]
    );

    // A single status omits the field.
    let covered = library(&[
        "check missing_block: absent accept chi2 <= 4",
        "check undecided",
    ]);
    let (clean, json) = summary(&covered, "0", "0");
    assert_eq!(clean.status, AuditStatus::Consistent);
    assert!(clean.secondary_statuses.is_empty());
    assert!(json.get("secondary_statuses").is_none(), "{json}");
    let (single, json) = summary(&covered, "3", "0");
    assert_eq!(single.status, AuditStatus::SystematicsLimited);
    assert_eq!(single.coverage, ScopeCoverage::Complete);
    assert_eq!(single.empirical, EmpiricalResult::Agreement);
    assert_eq!(
        single.tested_domain.witness_obligation.as_deref(),
        Some("frozen::global_joint")
    );
    assert!(json.get("secondary_statuses").is_none(), "{json}");

    // The terminal and Markdown reports list the secondary statuses.
    let fixture = Fixture::new(&library(&[]), &candidate("3", "0"));
    let dir = tempdir().unwrap();
    let out = dir.path().join("attempt-1");
    let run = plumb::runner::run_audit(
        &fixture.target,
        plumb::runner::AuditSelection {
            theory: Some("proposal"),
            scope: Some("frozen"),
            witness: None,
        },
        plumb::runner::RunOptions {
            std_root: Some(&fixture.std),
            out_dir: Some(&out),
            ..Default::default()
        },
    )
    .unwrap();
    let terminal = plumb::report::render_terminal_summary(&run.receipt.body);
    assert!(
        terminal.contains("also         unresolved, systematics_limited"),
        "{terminal}"
    );
    let md = fs::read_to_string(out.join("report.md")).unwrap();
    assert!(
        md.contains("- Also: `unresolved`, `systematics_limited`"),
        "{md}"
    );
}

#[test]
fn audit_fix_holds_coordinates_strictly_profiles_rest_and_preserves_price() {
    use plumb::domain::AuditStatus;
    let library = r#"
role demo.signal : m
role demo.offset : mag
measurement obs_sig : demo.signal = 10 +- 0.5 m
measurement obs_off : demo.offset = -19.3 +- 0.1 mag
scope frozen {
  check sig : obs_sig accept chi2 <= 4
  check off : obs_off accept chi2 <= 4
}
"#;
    let candidate = r#"
theory proposal {
  param x in [0, 20] m
  param m0 in [-19.6, -19.0] mag
  predict demo.signal = x
  predict demo.offset = m0
}
"#;
    let fixture = Fixture::new(library, candidate);
    let dir = tempdir().unwrap();

    // Baseline unfixed audit: passes and records original complexity/price.
    let unfixed = plumb::runner::run_audit(
        &fixture.target,
        plumb::runner::AuditSelection {
            theory: Some("proposal"),
            scope: Some("frozen"),
            witness: None,
        },
        plumb::runner::RunOptions {
            std_root: Some(&fixture.std),
            ..Default::default()
        },
    )
    .unwrap();
    let unfixed_summary = unfixed.report.audit_summary.as_ref().unwrap();
    assert_eq!(unfixed_summary.status, AuditStatus::Consistent);
    assert!(unfixed_summary.tested_domain.fixed.is_empty());
    assert_eq!(
        unfixed_summary.tested_domain.kind,
        DomainKind::DeclaredDomain
    );
    assert_eq!(
        unfixed_summary
            .tested_domain
            .profiled
            .keys()
            .map(String::as_str)
            .collect::<Vec<_>>(),
        ["m0", "x"]
    );
    assert_eq!(
        unfixed_summary.tested_domain.witness_obligation.as_deref(),
        Some("frozen::global_joint")
    );
    assert!(unfixed_summary.tested_domain.proposed_witness.is_none());
    let unfixed_json = serde_json::to_value(&unfixed.receipt).unwrap();
    assert_eq!(
        unfixed_json["body"]["audit_summary"]["tested_domain"]["fixed"],
        serde_json::json!({})
    );

    let run_with_fix =
        |json_body: &str, witness_body: Option<&str>, out_dir: Option<&std::path::Path>| {
            let fix_path = dir.path().join("fix.json");
            fs::write(&fix_path, json_body).unwrap();
            let witness_path = witness_body.map(|body| {
                let path = dir.path().join("witness.json");
                fs::write(&path, body).unwrap();
                path
            });
            plumb::runner::run_audit(
                &fixture.target,
                plumb::runner::AuditSelection {
                    theory: Some("proposal"),
                    scope: Some("frozen"),
                    witness: witness_path.as_deref(),
                },
                plumb::runner::RunOptions {
                    std_root: Some(&fixture.std),
                    out_dir,
                    cache: false,
                    fix: Some(&fix_path),
                    ..Default::default()
                },
            )
        };

    // 1. Pass: fix `x` to 10 m, leave `m0` free to profile over [-19.6, -19.0] mag.
    let ok_out = dir.path().join("ok_out");
    let fixed_ok = run_with_fix(r#"{"x": "10 m"}"#, None, Some(&ok_out)).unwrap();
    let ok_summary = fixed_ok.report.audit_summary.as_ref().unwrap();
    assert_eq!(ok_summary.status, AuditStatus::Consistent);
    assert_eq!(
        ok_summary.tested_domain.fixed.get("x").map(String::as_str),
        Some("10 m")
    );
    assert_eq!(ok_summary.tested_domain.kind, DomainKind::FixedSlice);
    assert_eq!(ok_summary.tested_domain.profiled.len(), 1);
    assert!(ok_summary.tested_domain.profiled["m0"].lo.contains("mag"));
    let ok_md = fs::read_to_string(ok_out.join("report.md")).unwrap();
    assert!(ok_md.contains("this fixed slice only"));
    assert!(ok_md.contains("verified assignment in frozen::global_joint"));
    assert!(ok_md.contains("- fixed `x = 10 m`"), "{ok_md}");
    // Complexity / price must be preserved from original theory declaration (no extra literals).
    assert_eq!(ok_summary.complexity, unfixed_summary.complexity);
    // Fix file is hashed into inputs_sha256.
    assert_ne!(
        fixed_ok.receipt.envelope.inputs_sha256,
        unfixed.receipt.envelope.inputs_sha256
    );

    // 1b. Pass with combined `--fix` + `--witness` on disjoint parameters.
    let combined = run_with_fix(r#"{"x": "10 m"}"#, Some(r#"{"m0": "-19.3 mag"}"#), None).unwrap();
    let combined_summary = combined.report.audit_summary.as_ref().unwrap();
    assert_eq!(combined_summary.status, AuditStatus::Consistent);
    assert_eq!(
        combined_summary
            .tested_domain
            .fixed
            .get("x")
            .map(String::as_str),
        Some("10 m")
    );
    assert!(!combined_summary.tested_domain.fixed.contains_key("m0"));
    assert_eq!(
        combined_summary
            .tested_domain
            .proposed_witness
            .as_ref()
            .unwrap()["m0"],
        "-19.3 mag"
    );
    assert_eq!(
        combined_summary.tested_domain.profiled,
        ok_summary.tested_domain.profiled
    );
    let fallback = run_with_fix(r#"{"x": "10 m"}"#, Some(r#"{"m0": "-19 mag"}"#), None).unwrap();
    let domain = &fallback
        .report
        .audit_summary
        .as_ref()
        .unwrap()
        .tested_domain;
    assert_eq!(domain.proposed_witness.as_ref().unwrap()["m0"], "-19 mag");
    let verified = &fallback.report.findings[domain.witness_obligation.as_ref().unwrap()];
    assert_ne!(verified.measures["witness.m0"], "-19");

    // 1c. Refusal: one parameter in both `--fix` and `--witness`.
    let doubled = run_with_fix(r#"{"x": "10 m"}"#, Some(r#"{"x": "9 m"}"#), None);
    let Err(plumb::runner::RunnerError::Diagnostics { diagnostics, .. }) = doubled else {
        panic!("{doubled:?}");
    };
    assert_eq!(diagnostics[0].code.as_deref(), Some("P0121"));
    assert_eq!(
        diagnostics[0].help,
        [
            "Keep the parameter in `--fix` to hold it at that value, or in `--witness` to start the search there."
        ]
    );

    // 2. Conflict without fallback to box: fix `x` to 2 m (inside [0, 20] m, but far from 10 +- 0.5 m).
    let fixed_bad = run_with_fix(r#"{"x": "2 m"}"#, None, None).unwrap();
    let bad_summary = fixed_bad.report.audit_summary.as_ref().unwrap();
    assert_eq!(bad_summary.status, AuditStatus::Contradicted);
    assert_eq!(bad_summary.empirical, EmpiricalResult::Conflict);
    assert_eq!(
        bad_summary.next_action,
        plumb::domain::NextAction::ReviewSlice
    );
    assert!(bad_summary.tested_domain.witness_obligation.is_none());
    let fixed_point = run_with_fix(r#"{"x":"2 m","m0":"-19.3 mag"}"#, None, None).unwrap();
    let point = fixed_point.report.audit_summary.unwrap();
    assert_eq!(point.empirical, EmpiricalResult::Conflict);
    assert_eq!(point.next_action, plumb::domain::NextAction::ReviewPoint);
    assert_eq!(point.tested_domain.kind, DomainKind::FixedPoint);
    assert!(point.tested_domain.profiled.is_empty());
    assert!(
        plumb::report::render_terminal_summary(&fixed_point.receipt.body)
            .contains("this point only")
    );
    assert_eq!(bad_summary.complexity, unfixed_summary.complexity);
    assert_eq!(
        bad_summary.tested_domain.fixed.get("x").map(String::as_str),
        Some("2 m")
    );
    assert_ne!(
        fixed_bad.receipt.envelope.inputs_sha256,
        fixed_ok.receipt.envelope.inputs_sha256
    );

    // 3. Refusal: unknown parameter name.
    let unknown = run_with_fix(r#"{"no_such_param": "1 m"}"#, None, None).unwrap_err();
    assert_eq!(unknown.exit_code(), 2);
    assert!(
        unknown.to_string().contains("unknown fixed parameter"),
        "{unknown}"
    );

    // 4. Refusal: fixed value outside theory's declared [0, 20] m box.
    let out_of_box = run_with_fix(r#"{"x": "25 m"}"#, None, None).unwrap_err();
    assert_eq!(out_of_box.exit_code(), 2);
    assert!(
        out_of_box.to_string().contains("declared box"),
        "{out_of_box}"
    );

    // 5. Refusal: dimension mismatch on fixed coordinate.
    let bad_dim = run_with_fix(r#"{"x": "10 s"}"#, None, None).unwrap_err();
    assert_eq!(bad_dim.exit_code(), 2);
}

#[test]
fn named_audit_checks_distinguish_an_effective_reader_from_an_exact_cancellation() {
    let active = r#"
role signal
measurement a: signal = 0 +- 1
theory proposal { param x in [-10,10] predict signal = x }
compare probe: a ~ proposal accept chi2 <= 1 by consistency_graph
scope frozen { check probe }
"#;
    for (expression, unused) in [("x", false), ("x - x", true)] {
        let source = active.replace("signal = x }", &format!("signal = {expression} }}"));
        let run = Fixture::new(&source, "").report(&[]);
        let summary = run.audit_summary.unwrap();
        assert_eq!(summary.empirical, EmpiricalResult::Agreement);
        assert_eq!(summary.unused_parameters.contains(&"x".to_string()), unused);
    }
}

#[test]
fn named_checks_use_the_selected_fixed_point_and_search_seed() {
    let library = r#"
role signal
measurement a: signal = 0 +- 1
theory proposal { param x in [-10,10] predict signal = x }
compare probe: a ~ proposal accept chi2 <= 1 by consistency_graph
scope frozen { check probe }
"#;
    let f = Fixture::new(library, "");
    let path = f.dir.path().join("point.json");
    let point = path.to_str().unwrap();
    let fixed = ["--fix", point];
    let seed = ["--witness", point];
    fs::write(&path, r#"{"x":"6"}"#).unwrap();
    let miss = f.report(&fixed);
    let summary = miss.audit_summary.unwrap();
    assert_eq!(summary.empirical, EmpiricalResult::Conflict);
    assert_eq!(summary.next_action, plumb::domain::NextAction::ReviewPoint);
    let measures = &miss.findings["probe"].measures;
    assert_eq!(measures["at.x.fixed"], "6");
    assert_eq!(measures["chi2_min"].as_interval().unwrap().lo, "36");
    assert!(!measures.contains_key("witness.x"));
    assert_eq!(
        f.audit(&["--fix", point, "--deny", "empirical_conflict"])
            .status
            .code(),
        Some(1)
    );
    let fallback = f.report(&seed);
    assert_eq!(fallback.findings["probe"].measures["witness.x"], "0");
    let domain = fallback.audit_summary.unwrap().tested_domain;
    assert_eq!(domain.kind, DomainKind::DeclaredDomain);
    assert_eq!(domain.witness_obligation.as_deref(), Some("probe"));
    assert_eq!(domain.profiled["x"].lo, "-10");
    assert!(domain.unprobed.is_empty());
    fs::write(&path, r#"{"x":"1/2"}"#).unwrap();
    assert_eq!(
        f.report(&seed).findings["probe"].measures["witness.x"],
        "1/2"
    );
    fs::write(&path, r#"{"x":"0"}"#).unwrap();
    assert_eq!(
        f.report(&fixed).audit_summary.unwrap().status,
        AuditStatus::Consistent
    );
    fs::write(&path, r#"{"x":"6 m"}"#).unwrap();
    f.refuses(&fixed, "P0301");
    f.refuses(&seed, "P0301");
}

#[test]
fn empty_control_domains_cannot_certify_agreement_or_a_baseline_conflict() {
    let study = |bounds: &str, prediction: i32, method: &str, use_control: &str| {
        audit_mem_raw(
            &format!(
                r#"
role signal
role reference
measurement a: signal = 0 +- 1
measurement b: reference = 6 +- 1
theory control {{ param z in {bounds} predict reference = {prediction} }}
compare extra: b ~ control accept chi2 <= 1 by {method}
scope auxiliary {{ check extra }}
scope frozen {{
  check left: a accept chi2 <= 1
  {use_control}
}}
"#
            ),
            "theory proposal { predict signal = 0 predict reference = 6 }",
        )
    };
    for method in ["consistency_graph", "bounded_gaussian", "gaussian_ldlt"] {
        for extra in [
            "check extra",
            "share witness with auxiliary",
            "baseline control",
        ] {
            for bounds in ["[1, 0]", "[0, 1/0]"] {
                for prediction in [0, 6] {
                    let r = study(bounds, prediction, method, extra);
                    assert!(r.audit_summary.is_none(), "{bounds} {method} {extra}");
                    assert!(
                        r.diagnostics
                            .iter()
                            .any(|d| d.message.contains("bound") && d.message.contains("`z`")),
                        "{:?}",
                        r.diagnostics
                    );
                }
            }
        }
        let result = study("[0,1]", 6, method, "check extra");
        assert_eq!(
            result.audit_summary.unwrap().empirical,
            EmpiricalResult::Agreement
        );
        let conflict = study("[0,1]", 0, method, "check extra");
        assert_eq!(
            conflict.findings["extra"].disposition.class_key(),
            "conflict"
        );
        // An unlinked reference is outside this audit.
        let unrelated = study("[1,0]", 6, method, "");
        assert_eq!(
            unrelated.audit_summary.unwrap().empirical,
            EmpiricalResult::Agreement
        );
    }
}

#[test]
fn a_named_point_or_subbox_cannot_stand_in_for_the_audited_domain() {
    let check = |binding: &str, method: &str| {
        Fixture::new(
            &format!(
                r#"
role signal: m
measurement a: signal = 0 +- 1 m
theory proposal {{ param x in [-10,10] m predict signal = x }}
compare probe: a ~ proposal {binding} accept chi2 <= 1 by {method}
scope frozen {{ check probe }}
"#
            ),
            "",
        )
    };
    for method in ["consistency_graph", "bounded_gaussian", "gaussian_ldlt"] {
        let f = check("at x = 0.006 km", method);
        f.refuses(&[], "different domain");
        let path = f.dir.path().join("fixed.json");
        let fixed = ["--fix", path.to_str().unwrap()];
        fs::write(&path, r#"{"x":"6 m"}"#).unwrap();
        assert_eq!(
            f.report(&fixed).audit_summary.unwrap().empirical,
            EmpiricalResult::Conflict
        );
        fs::write(&path, r#"{"x":"0 m"}"#).unwrap();
        f.refuses(&fixed, "different domain");
        let implicit = check("", method);
        assert_eq!(
            implicit.report(&fixed).audit_summary.unwrap().empirical,
            EmpiricalResult::Agreement
        );
    }
    for binding in ["at x = 0 m", "at x in [5,10] m", "at x in [-20,20] m"] {
        check(binding, "consistency_graph").refuses(&[], "different domain");
    }
    let same = check("at x in [-0.01,0.01] km", "consistency_graph");
    assert_eq!(
        same.report(&[]).audit_summary.unwrap().status,
        AuditStatus::Consistent
    );
    let exact = Fixture::new(
        "role r\nmeasurement a: r = 0 +- 1\ntheory proposal { param x in [0,1] predict r = 0 }\ncompare probe: a ~ proposal accept chi2 <= 1 by gaussian_ldlt\nscope frozen { check probe }",
        "",
    );
    let path = exact.dir.path().join("seed.json");
    let seed = ["--witness", path.to_str().unwrap()];
    fs::write(&path, r#"{"x":"1"}"#).unwrap();
    assert_eq!(
        exact.report(&seed).audit_summary.unwrap().empirical,
        EmpiricalResult::Agreement
    );
    fs::write(&path, r#"{"x":"2"}"#).unwrap();
    exact.refuses(&seed, "declared box");
}

#[test]
fn named_checks_share_fixed_coordinates_but_may_refine_independent_seeds() {
    let library = r#"
role signal
role companion
measurement a: signal = 0 +- 1
measurement b: companion = 6 +- 1
theory model { param x in [-10,10] param y in [-10,10] predict signal = x predict companion = y }
compare first: a ~ model accept chi2 <= 1 by consistency_graph
compare second: b ~ model accept chi2 <= 1 by consistency_graph
scope frozen { check first share witness with other }
scope other { check second }
"#;
    let candidate = "import std.referee (model as proposal)";
    let f = Fixture::new(library, candidate);
    let path = f.dir.path().join("point.json");
    let point = path.to_str().unwrap();
    fs::write(&path, r#"{"x":"0", "y":"0"}"#).unwrap();
    let seeded = f.report(&["--witness", point]);
    let summary = seeded.audit_summary.unwrap();
    assert_eq!(summary.empirical, EmpiricalResult::Agreement);
    assert_eq!(seeded.findings["first"].measures["witness.y"], "0");
    assert_eq!(seeded.findings["second"].measures["witness.y"], "6");
    let joint = "frozen::shared_witness";
    assert_eq!(
        summary.tested_domain.witness_obligation.as_deref(),
        Some(joint)
    );
    assert_eq!(seeded.findings[joint].measures["witness.x"], "0");
    assert_eq!(seeded.findings[joint].measures["witness.y"], "6");
    let mixed = Fixture::new(
        &library.replace(
            "check first share witness with other",
            "share witness with other check trial: a accept chi2 <= 1",
        ),
        candidate,
    )
    .report(&["--witness", point]);
    let summary = mixed.audit_summary.unwrap();
    assert_eq!(summary.empirical, EmpiricalResult::Agreement);
    assert_eq!(
        summary.tested_domain.witness_obligation.as_deref(),
        Some(joint)
    );
    assert_eq!(mixed.findings["frozen::trial"].measures["witness.y"], "0");
    assert_eq!(mixed.findings["second"].measures["witness.y"], "6");
    let shared = &mixed.findings[joint].measures;
    assert_eq!(shared["chi2_min"].as_interval().unwrap().hi, "0");
    assert_eq!(shared["witness.x"], "0");
    assert_eq!(shared["witness.y"], "6");
    let fixed = f.report(&["--fix", point]);
    assert_eq!(
        fixed.audit_summary.unwrap().empirical,
        EmpiricalResult::Conflict
    );
    assert_eq!(fixed.findings["second"].disposition.class_key(), "conflict");
    fs::write(&path, r#"{"x":"0", "y":"6"}"#).unwrap();
    let pass = f.report(&["--fix", point]);
    let domain = pass.audit_summary.unwrap().tested_domain;
    let witness = &pass.findings[domain.witness_obligation.as_ref().unwrap()].measures;
    assert_eq!(witness["witness.x"], "0");
    assert_eq!(witness["witness.y"], "6");
    let coupled = Fixture::new(
        &library.replace("predict signal", "where x == y predict signal"),
        candidate,
    );
    let invalid = coupled.report(&["--fix", point]);
    assert_eq!(
        invalid.audit_summary.unwrap().empirical,
        EmpiricalResult::Undetermined
    );
    for id in ["first", "second"] {
        assert!(matches!(
            invalid.findings[id].disposition,
            Disposition::Blocked {
                reason: RefusalReason::DomainViolation,
                ..
            }
        ));
    }
}

#[test]
fn named_experiments_bind_the_referees_named_checks() {
    let f = Fixture::new(
        r#"
role signal
measurement a: signal = 0 +- 1
theory proposal { param x in [-10,10] predict signal = x }
compare probe: a ~ proposal accept chi2 <= 1 by consistency_graph
scope frozen { check probe }
"#,
        r#"
audit box_test: proposal against frozen { free x }
audit at_zero: proposal against frozen { fix x = 0 }
audit at_six: proposal against frozen { fix x = 6 }
audit wrong: proposal against frozen { fix x = 6 m }
"#,
    );
    let run = |case| {
        Command::new(env!("CARGO_BIN_EXE_plumb"))
            .arg("audit")
            .arg(&f.target)
            .arg("--std")
            .arg(&f.std)
            .args(["--case", case, "--json"])
            .output()
            .unwrap()
    };
    for (case, empirical, fixed) in [
        ("at_zero", EmpiricalResult::Agreement, Some("0")),
        ("at_six", EmpiricalResult::Conflict, Some("6")),
        ("box_test", EmpiricalResult::Agreement, None),
        ("at_zero", EmpiricalResult::Agreement, Some("0")),
    ] {
        let out = run(case);
        assert!(out.status.success(), "{out:?}");
        let report: Report = serde_json::from_slice(&out.stdout).unwrap();
        let summary = report.audit_summary.unwrap();
        assert_eq!(summary.empirical, empirical);
        assert_eq!(summary.experiment.unwrap().name, case);
        assert_eq!(
            summary.tested_domain.fixed.get("x").map(String::as_str),
            fixed
        );
        assert_eq!(
            report.findings["probe"]
                .measures
                .get("at.x.fixed")
                .map(ToString::to_string)
                .as_deref(),
            fixed
        );
    }
    super::assert_cli_refused(run("wrong"), "P0301");
}

#[test]
fn failed_proof_or_missing_comparison_is_not_an_empirical_conflict_or_agreement() {
    let candidate = "theory proposal { predict signal = 0 }";
    for (proof, expected) in [
        ("1 == 2", AuditStatus::Contradicted),
        ("1 == 1", AuditStatus::Unresolved),
    ] {
        let library = format!(
            "role signal\nclaim mathematical: {proof} by exact_rational\nscope frozen {{ check mathematical }}"
        );
        let fixture = Fixture::new(&library, candidate);
        let audit = fixture.report(&[]).audit_summary.unwrap();
        assert_eq!(audit.status, expected);
        assert_eq!(audit.coverage, ScopeCoverage::Complete);
        assert_eq!(audit.empirical, EmpiricalResult::Undetermined);
        assert_eq!(
            audit.conflicts.is_empty(),
            expected != AuditStatus::Contradicted
        );
        assert!(
            fixture
                .audit(&["--deny", "empirical_conflict"])
                .status
                .success()
        );
        assert_eq!(
            fixture.audit(&["--deny", "contradicted"]).status.code(),
            Some(i32::from(expected == AuditStatus::Contradicted))
        );
    }
}

#[test]
fn an_unbounded_systematic_and_an_unused_parameter_have_separate_evidence() {
    use plumb::domain::{Degeneracy, NextAction};
    let library = r#"
role signal
measurement datum : signal {
  value 0
  bounded offset : abs(delta) <= inf along 1
  noise gaussian(sigma = 1)
}
scope frozen { check probe: datum accept chi2 <= 1 }
"#;
    let candidate = "theory proposal { param x in [-1,1] predict signal = x }";
    let fixture = Fixture::new(library, candidate);
    let summary = fixture.report(&[]).audit_summary.unwrap();
    assert_eq!(summary.status, AuditStatus::Unaffected);
    assert_eq!(summary.next_action, NextAction::ConstrainDegeneracy);
    assert_eq!(summary.empirical, EmpiricalResult::Undetermined);
    assert_eq!(summary.coverage, ScopeCoverage::Complete);
    assert!(summary.unused_parameters.is_empty());
    assert!(
        matches!(&summary.non_identifiable["frozen::probe"], Degeneracy::UnboundedSystematics(names) if names.len() == 1 && names[0].contains("offset"))
    );
    assert_eq!(
        fixture.audit(&["--deny", "non_identifiable"]).status.code(),
        Some(1)
    );
    assert!(
        fixture
            .audit(&["--deny", "unused_parameters"])
            .status
            .success()
    );
    let unused = Fixture::new(
        &library.replace("inf along 1", "1 along 1"),
        &candidate.replace("= x", "= x - x"),
    );
    assert_eq!(
        unused.audit(&["--deny", "unused_parameters"]).status.code(),
        Some(1)
    );
    assert!(
        unused
            .audit(&["--deny", "non_identifiable"])
            .status
            .success()
    );
}

#[test]
fn one_confirmed_accommodation_does_not_hide_an_inconclusive_baseline_reader() {
    let library = r#"
role first
role second
measurement a: first = 5 +- 1
measurement b: second = 1 +- 1
theory reference { predict first = 0 }
scope frozen {
  baseline reference
  limit price <= 0
  check left: a accept chi2 <= 1
  check right: b accept chi2 <= 1
}
"#;
    let candidate = "theory proposal extends reference { param x in [0,6] param y in [0,3] override predict first = x predict second = y }";
    let fixture = Fixture::new(library, candidate);
    let report = fixture.report(&[]);
    let summary = report.audit_summary.as_ref().unwrap();
    assert_eq!(summary.empirical, EmpiricalResult::Agreement);
    assert_eq!(summary.coverage, ScopeCoverage::Complete);
    assert_eq!(summary.status, AuditStatus::Accommodation);
    assert_eq!(summary.secondary_statuses, [AuditStatus::Unresolved]);
    assert_eq!(
        summary.predictive_surplus.status,
        SurplusStatus::Accommodation
    );
    let baseline = &summary.predictive_surplus.baselines["reference"];
    assert_eq!(baseline.accommodated_parameters, ["x".to_owned()].into());
    assert_eq!(baseline.inconclusive_parameters, ["y".to_owned()].into());
    assert_eq!(baseline.conflict_core, ["a".to_owned()].into());
    assert_eq!(baseline.possible_core, ["b".to_owned()].into());
    assert_eq!(summary.study_admission.status, AdmissionStatus::Rejected);
    for deny in [
        "unresolved",
        "accommodation",
        "surplus_inconclusive",
        "policy_rejected",
        "incomplete",
        "undetermined",
    ] {
        let out = fixture.audit(&["--json", "--deny", deny]);
        assert_eq!(
            out.status.code(),
            Some(i32::from(!matches!(deny, "incomplete" | "undetermined"))),
            "{out:?}"
        );
        assert_eq!(
            serde_json::from_slice::<Report>(&out.stdout).unwrap(),
            report
        );
    }
    let dir = fixture.dir.path().join("attempt");
    let out = fixture.audit(&["--out", dir.to_str().unwrap()]);
    let receipt = plumb::runner::load_receipt(&dir.join("receipt.json")).unwrap();
    let mut json = serde_json::to_value(receipt).unwrap();
    assert!(super::receipts::receipt_matches_schema(&json));
    json["body"]["audit_summary"]["predictive_surplus"]["baselines"]["reference"]["extra"] =
        true.into();
    assert!(!super::receipts::receipt_matches_schema(&json));
    assert!(serde_json::from_value::<plumb::domain::Receipt>(json).is_err());
    for text in [
        String::from_utf8(out.stdout).unwrap(),
        fs::read_to_string(dir.join("report.md")).unwrap(),
    ] {
        for required in [
            "accommodated",
            "inconclusive",
            "reference",
            "independent predictive power",
        ] {
            assert!(text.contains(required), "{text}");
        }
    }
}

#[test]
fn systematic_offsets_and_unused_parameters_do_not_skip_the_baseline_test() {
    let library = r#"
role signal
measurement datum: signal = 5 +- 1 { bounded drift: abs(delta) <= 2 along 1 }
theory reference { predict signal = 0 }
scope frozen {
  baseline reference
  limit free_parameters <= 0
  check probe: datum accept chi2 <= 1
}
"#;
    let candidate = "theory proposal extends reference { param x in [0,3] param unused in [0,1] override predict signal = x }";
    let summary = audit_mem(library, candidate).audit_summary.unwrap();
    assert_eq!(summary.status, AuditStatus::Unaffected);
    assert_eq!(
        summary.secondary_statuses,
        [AuditStatus::SystematicsLimited, AuditStatus::Accommodation]
    );
    assert_eq!(summary.empirical, EmpiricalResult::Agreement);
    assert_eq!(summary.study_admission.status, AdmissionStatus::Rejected);
    assert_eq!(summary.unused_parameters, ["unused"]);
    assert_eq!(summary.accommodation.unwrap().parameters, ["x"]);
    let baseline = &summary.predictive_surplus.baselines["reference"];
    assert!(baseline.readers["unused"].is_empty());
    assert!(baseline.inconclusive_parameters.is_empty());
}

#[test]
fn a_sibling_baselines_fixed_coordinate_is_added_freedom_when_reopened() {
    let library = r#"
role signal
measurement datum: signal = 5 +- 1
theory parent { param x in [0,6] predict signal = x }
theory reference extends parent { override param x in [0,0] }
scope frozen {
  baseline reference
  limit free_parameters <= 0
  check probe: datum accept chi2 <= 1
}
"#;
    let candidate = "theory proposal extends parent {}";
    let summary = audit_mem(library, candidate).audit_summary.unwrap();
    assert_eq!(summary.empirical, EmpiricalResult::Agreement);
    assert_eq!(summary.status, AuditStatus::Accommodation);
    assert_eq!(summary.study_admission.status, AdmissionStatus::Rejected);
    assert_eq!(summary.accommodation.unwrap().parameters, ["x"]);
    let unchanged = audit_mem(
        &library.replace("baseline reference", "baseline parent"),
        candidate,
    )
    .audit_summary
    .unwrap();
    assert_eq!(unchanged.status, AuditStatus::Consistent);
    assert_eq!(
        unchanged.predictive_surplus.status,
        SurplusStatus::NoAddedParameters
    );
    assert!(
        unchanged.predictive_surplus.baselines["parent"]
            .readers
            .is_empty()
    );
}

#[test]
fn a_box_coordinate_in_a_domain_constraint_can_be_unused_by_the_observations() {
    let report = audit_mem(
        "role r\nmeasurement d: r = 0 +- 1\nscope frozen { check probe: d accept chi2 <= 1 }",
        "theory proposal { param x in [-1,1] param z in [0,1] where z >= 0 predict r = x }",
    );
    let summary = report.audit_summary.unwrap();
    assert_eq!(summary.empirical, EmpiricalResult::Agreement);
    assert_eq!(summary.status, AuditStatus::Unaffected);
    assert_eq!(summary.unused_parameters, ["z"]);
    assert_eq!(summary.tested_domain.constraints, ["z >= 0"]);
    assert_eq!(summary.tested_domain.profiled["z"].lo, "0");
    assert_eq!(summary.tested_domain.profiled["z"].hi, "1");
    assert!(summary.tested_domain.unprobed.is_empty());
}

#[test]
fn typed_questions_require_distinct_declared_roles_and_known_premises() {
    refuses_mem(
        &LIBRARY.replace(
            "open unknown",
            "open unknown: guess (particle.delta) -> cosmo.ruler",
        ),
        CANDIDATE,
        "`physical` or `measurement`",
    );
    for (link, reason) in [
        ("(particle.delta) -> particle.delta", "distinct roles"),
        (
            "(particle.delta, particle.delta) -> cosmo.ruler",
            "particle.delta",
        ),
        ("(particle.missing) -> cosmo.ruler", "particle.missing"),
        ("(particle.delta) -> cosmo.missing", "cosmo.missing"),
        (
            "(particle.delta) -> cosmo.ruler requires regime.unreviewed",
            "regime.unreviewed",
        ),
    ] {
        refuses_mem(
            &LIBRARY.replace("open unknown", &format!("open unknown: physical {link}")),
            CANDIDATE,
            reason,
        );
    }
}
