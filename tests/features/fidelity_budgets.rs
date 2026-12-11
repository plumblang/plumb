use plumb::check::{MemoryStore, Report, audit_with_modules, audit_with_modules_and_fixed};
use plumb::domain::{AuditStatus, Disposition, Finding, RefusalReason};
use plumb::runner::{ParityReport, lock_dir, run_parity};
use plumb::syntax::span::{FileId, SourceFile};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use tempfile::{TempDir, tempdir};

const OBSERVATIONS: &str = r#"
assumption regime.first : RegimeApproximation
assumption regime.second : RegimeApproximation
role probe.summary
role probe.middle
role probe.direct
role probe.anchor
inference compressed : probe.summary = 0 +- 1 {
  conditioned on compression requires regime.first
}
measurement anchor : probe.anchor = 2 +- 1
"#;

const FIRST_HOP: &str = r#"
inference middle : probe.middle = 0 +- 1 {
  conditioned on reduction requires regime.second
  supersedes compressed when not regime.first
}
"#;

const SCALAR: &str = r#"
measurement direct : probe.direct = 0 +- 1 {
  supersedes compressed when not regime.first
}
"#;

const VECTOR: &str = r#"
artifact row_axes : Axes from "axes.json" rows 2
measurement direct : Vector[row_axes, Dimensionless] {
  value 0
  noise gaussian(sigma = 1)
  supersedes compressed when not regime.first
}
"#;

const AXES: &str = r#"{"schema_version":"plumb.axis_manifest/v1","id":"pair","items":[
    {"id":"a","role":"probe.direct","unit":"1","coordinate":"a"},
    {"id":"b","role":"probe.direct","unit":"1","coordinate":"b"}
]}"#;

const CANDIDATE: &str = r#"
theory proposal {
  param x in [0,4]
  predict probe.summary = 0
  predict probe.middle = 0
  predict probe.direct = x
  predict probe.anchor = x
}
"#;

fn mem_store() -> MemoryStore {
    let mut store = MemoryStore::default();
    let bytes = AXES.as_bytes().to_vec();
    let sha = format!("{:x}", Sha256::digest(&bytes));
    store.insert_path("axes.json", sha, bytes);
    store
}

fn point_map() -> BTreeMap<String, String> {
    BTreeMap::from([("x".into(), "2".into())])
}

fn audit_mem(
    library: &str,
    candidate: &str,
    witness: Option<&BTreeMap<String, String>>,
    fixed: Option<&BTreeMap<String, String>>,
) -> Report {
    audit_with_modules_and_fixed(
        &[SourceFile::new("proposal.plumb", candidate)],
        &BTreeMap::from([(
            "referee".into(),
            SourceFile::with_id(FileId(1), "referee.plumb", library),
        )]),
        &mem_store(),
        "proposal",
        "frozen",
        witness,
        fixed,
    )
}

struct Fixture {
    library: String,
    candidate: String,
    disk: Option<(TempDir, PathBuf, PathBuf, PathBuf)>,
}

impl Fixture {
    fn new(library: &str, candidate: &str) -> Self {
        Self {
            library: library.to_owned(),
            candidate: candidate.to_owned(),
            disk: None,
        }
    }

    fn audit(&self, options: &[&str]) -> Report {
        let report = self.run(options);
        assert!(
            !report
                .diagnostics
                .iter()
                .any(|d| d.severity == plumb::syntax::diag::Severity::Error),
            "{:#?}",
            report.diagnostics
        );
        report
    }

    fn run(&self, options: &[&str]) -> Report {
        let point = point_map();
        let (witness, fixed) = match options.first().copied() {
            Some("--witness") => (Some(&point), None),
            Some("--fix") => (None, Some(&point)),
            None => (None, None),
            other => panic!("unsupported test option: {other:?}"),
        };
        audit_mem(&self.library, &self.candidate, witness, fixed)
    }

    fn parity(&mut self) -> ParityReport {
        if self.disk.is_none() {
            let dir = tempdir().unwrap();
            let library_dir = dir.path().join("std");
            fs::create_dir(&library_dir).unwrap();
            fs::write(library_dir.join("referee.plumb"), &self.library).unwrap();
            fs::write(library_dir.join("axes.json"), AXES).unwrap();
            lock_dir(&library_dir).unwrap();
            let proposal = dir.path().join("proposal.plumb");
            fs::write(&proposal, &self.candidate).unwrap();
            let point = dir.path().join("point.json");
            fs::write(&point, r#"{"x":"2"}"#).unwrap();
            self.disk = Some((dir, library_dir, proposal, point));
        }
        let (_, library, candidate, point) = self.disk.as_ref().unwrap();
        run_parity(candidate, Some(library), "proposal", "frozen", point).unwrap()
    }
}

fn outcome(report: &Report, id: &str, expected: &str) {
    let finding = &report.findings[&format!("frozen::{id}")];
    assert_eq!(finding.disposition.class_key(), expected, "{finding:#?}");
}

fn refuses_budget(finding: &Finding, expected: &str) {
    assert!(
        matches!(&finding.disposition, Disposition::Blocked {
            reason: RefusalReason::IncompatibleConditioning, detail, ..
        } if detail.contains(expected)),
        "{finding:#?}"
    );
}

#[test]
fn scalar_inherits_the_scope_cut_and_vector_gets_its_own() {
    let candidate = CANDIDATE
        .replace("x in [0,4]", "x in [2,2]")
        .replace("predict probe.direct = x", "predict probe.direct = 2");
    let run = |deeper, cut: &str| {
        Fixture::new(
            &format!(
                "{OBSERVATIONS}{deeper}
scope frozen {{ check early: compressed accept chi2 <= 4 {cut} }}"
            ),
            &candidate,
        )
        .audit(&[])
    };
    let scalar = run(SCALAR, "");
    outcome(&scalar, "early", "compared");
    assert_eq!(scalar.findings["frozen::early"].observed[0].name, "direct");

    let refused = run(VECTOR, "");
    refuses_budget(
        &refused.findings["frozen::early"],
        "supply a replacement budget",
    );
    assert_eq!(
        refused.audit_summary.unwrap().status,
        AuditStatus::Incomplete
    );
    for (cut, disposition, verdict) in [
        ("<= 8", "compared", AuditStatus::Consistent),
        ("< 8", "conflict", AuditStatus::Contradicted),
    ] {
        let report = run(VECTOR, &format!("when direct accept chi2 {cut}"));
        outcome(&report, "early", disposition);
        assert_eq!(report.audit_summary.unwrap().status, verdict);
        let note = report.findings["frozen::early"].measures["supersession"]
            .as_str()
            .unwrap();
        assert!(
            note.contains(&format!("when direct accept chi2 {cut}")),
            "{note}"
        );
    }
}

#[test]
fn each_hop_must_have_an_applicable_cut_when_the_scope_declares_replacements() {
    let second_hop = VECTOR.replace(
        "compressed when not regime.first",
        "middle when not regime.second",
    );
    let candidate = CANDIDATE
        .replace("x in [0,4]", "x in [2,2]")
        .replace("predict probe.direct = x", "predict probe.direct = 2");
    let run = |check: &str| {
        Fixture::new(
            &format!(
                "{OBSERVATIONS}{FIRST_HOP}{second_hop}
scope frozen {{ check early: {check} }}"
            ),
            &candidate,
        )
        .audit(&[])
    };
    for (cut, disposition) in [("<= 8", "compared"), ("< 8", "conflict")] {
        let report = run(&format!(
            "compressed accept chi2 <= 16 when middle accept chi2 <= 1 when direct accept chi2 {cut}"
        ));
        outcome(&report, "early", disposition);
        let finding = &report.findings["frozen::early"];
        assert_eq!(finding.observed[0].name, "direct");
        assert_eq!(
            finding.measures["supersession"],
            format!(
                "compressed -> middle when not regime.first; when middle accept chi2 <= 1; middle -> direct when not regime.second; when direct accept chi2 {cut}"
            )
        );
    }

    for (check, refused_group, recorded_hop) in [
        (
            "compressed accept chi2 <= 16",
            "[direct]",
            Some("compressed -> middle"),
        ),
        (
            "compressed accept chi2 <= 16 when middle accept chi2 <= 1",
            "[direct]",
            Some("when middle accept chi2 <= 1"),
        ),
        (
            "compressed, middle accept chi2 <= 16 when direct accept chi2 <= 8",
            "[middle]",
            None,
        ),
    ] {
        let report = run(check);
        let finding = &report.findings["frozen::early"];
        refuses_budget(finding, refused_group);
        match recorded_hop {
            Some(note) => assert!(
                finding.measures["supersession"]
                    .as_str()
                    .unwrap()
                    .contains(note)
            ),
            None => assert!(!finding.measures.contains_key("supersession")),
        }
        assert_eq!(
            report.audit_summary.unwrap().status,
            AuditStatus::Incomplete
        );
    }
    outcome(
        &run(
            "compressed, middle accept chi2 <= 16 when middle accept chi2 <= 1 when direct accept chi2 <= 8",
        ),
        "early",
        "compared",
    );
    let intermediate = "compressed, anchor accept chi2 <= 16 when middle, anchor accept chi2 <= 1";
    let mixed = run(&format!(
        "{intermediate} when direct, anchor accept chi2 <= 8"
    ));
    outcome(&mixed, "early", "compared");
    assert_eq!(
        mixed.findings["frozen::early"]
            .observed
            .iter()
            .map(|o| o.name.as_str())
            .collect::<Vec<_>>(),
        ["direct", "anchor"],
    );
    let partial = run(&format!("{intermediate} when direct accept chi2 <= 8"));
    refuses_budget(
        &partial.findings["frozen::early"],
        "complete routed block [direct, anchor]",
    );
    let allowed = format!(
        "{OBSERVATIONS}{FIRST_HOP}{second_hop}
         scope frozen {{
           allow regime.second
           check early: compressed accept chi2 <= 16
             when middle accept chi2 <= 1
             when direct accept chi2 <= 8
         }}"
    );
    let keeps_second = candidate.replace(
        "predict probe.middle = 0",
        "predict probe.middle = 2 assuming regime.second",
    );
    let stops_at_middle = Fixture::new(&allowed, &keeps_second).audit(&[]);
    outcome(&stops_at_middle, "early", "conflict");
    assert_eq!(
        stops_at_middle.findings["frozen::early"].observed[0].name,
        "middle"
    );
}

#[test]
fn a_group_cut_covers_retained_observations_and_keeps_their_own_cuts() {
    let run = |budgets: &str, retained: &str| {
        let library = format!(
            "{OBSERVATIONS}{SCALAR}
scope frozen {{ check early: compressed, anchor accept chi2 <= 16, anchor.chi2 {retained} {budgets} }}"
        );
        let fixture = Fixture::new(&library, CANDIDATE);
        fixture.audit(&["--fix"])
    };
    // Direct contributes 4, while the retained observation is exactly on its budget.
    let complete = "when direct, anchor accept chi2 <= 4";
    outcome(&run(complete, "<= 0"), "early", "compared");
    let strict = run(complete, "< 0");
    outcome(&strict, "early", "conflict");
    assert_eq!(
        strict.audit_summary.unwrap().status,
        AuditStatus::Contradicted
    );
    outcome(
        &run("when direct, anchor accept chi2 < 4", "<= 0"),
        "early",
        "conflict",
    );

    refuses_budget(
        &run("when direct accept chi2 <= 4", "<= 0").findings["frozen::early"],
        "complete routed block",
    );
    refuses_budget(
        &run(&format!("{complete} when direct accept chi2 <= 9"), "<= 0").findings["frozen::early"],
        "competing replacement budgets",
    );
}

#[test]
fn reversed_retained_cuts_have_the_same_verdict_in_audit_and_parity() {
    let candidate = CANDIDATE.replace("predict probe.anchor = x", "predict probe.anchor = 1");
    for (cut, expected) in [
        ("anchor.chi2 <= 0", "conflict"),
        ("0 >= anchor.chi2", "conflict"),
        ("anchor.chi2 < 1", "conflict"),
        ("1 > anchor.chi2", "conflict"),
        ("1 >= anchor.chi2", "compared"),
    ] {
        let library = format!(
            "{OBSERVATIONS}{SCALAR}
measurement bystander : probe.middle = 0 +- 1
scope frozen {{
  check early: compressed, anchor accept chi2 <= 16, {cut}
    when direct, anchor accept chi2 <= 5
  check late: bystander accept chi2 <= 1
}}"
        );
        let mut fixture = Fixture::new(&library, &candidate);
        let audit = fixture.audit(&["--fix"]);
        let parity = fixture.parity();
        for id in ["early", "global_joint"] {
            outcome(&audit, id, expected);
            assert_eq!(
                parity.points[0].blocks[&format!("frozen::{id}")].disposition,
                expected,
                "{cut}"
            );
        }
    }
}

#[test]
fn budget_replacement_refuses_an_unrecognized_cut() {
    for cut in ["anchor.chi2 >= 1", "chi2 <= anchor.chi2"] {
        let library = format!(
            "{OBSERVATIONS}{SCALAR}
scope frozen {{
  check early: compressed, anchor accept chi2 <= 16, {cut}
    when direct, anchor accept chi2 <= 5
}}"
        );
        let mut fixture = Fixture::new(&library, CANDIDATE);
        let report = fixture.audit(&[]);
        outcome(&report, "early", "blocked");
        assert_eq!(
            report.audit_summary.unwrap().status,
            AuditStatus::Incomplete
        );

        let parity = fixture.parity();
        let block = &parity.points[0].blocks["frozen::early"];
        assert_eq!(block.disposition, "blocked", "{block:#?}");
        assert!(
            block
                .detail
                .as_deref()
                .is_some_and(|detail| detail.contains("unrecognized acceptance cut")),
            "{block:#?}"
        );
    }
}

#[test]
fn dropping_one_more_premise_cannot_bypass_another_route_cut() {
    let library = format!(
        "{OBSERVATIONS}{}\n{}",
        SCALAR,
        r#"
measurement alternate : probe.middle = 0 +- 1 {
  supersedes compressed when not regime.second
}
scope frozen {
  allow regime.second
  check early: compressed accept chi2 <= 16
    when direct accept chi2 <= 1
    when direct, alternate accept chi2 <= 16
}
"#
    )
    .replace(
        "compression requires regime.first",
        "compression requires regime.first, regime.second",
    );
    let candidate = CANDIDATE
        .replace("predict probe.direct = x", "predict probe.direct = 2")
        .replace(
            "predict probe.summary = 0",
            "predict probe.summary = 0 assuming regime.second",
        );
    let one_missing = Fixture::new(&library, &candidate).audit(&[]);
    outcome(&one_missing, "early", "conflict");

    let both_missing =
        Fixture::new(&library, &candidate.replace(" assuming regime.second", "")).audit(&[]);
    refuses_budget(
        &both_missing.findings["frozen::early"],
        "competing replacement budgets",
    );
}

#[test]
fn two_replacements_of_the_same_role_require_a_group_cut() {
    let library = format!(
        "{OBSERVATIONS}{SCALAR}
         measurement repeat : probe.direct = 1 +- 1 {{
           supersedes compressed when not regime.first
         }}
         scope frozen {{ check early: compressed accept chi2 <= 4 BUDGET }}"
    );
    let refused = Fixture::new(&library.replace("BUDGET", ""), CANDIDATE).audit(&[]);
    refuses_budget(
        &refused.findings["frozen::early"],
        "declare one replacement budget for the complete group",
    );
    let passed = Fixture::new(
        &library.replace("BUDGET", "when repeat, direct accept chi2 <= 1"),
        CANDIDATE,
    )
    .audit(&[]);
    outcome(&passed, "early", "compared");
}

#[test]
fn cycles_refuse_and_duplicate_budget_groups_fail_preflight() {
    let observations = OBSERVATIONS.replace(
        "conditioned on compression requires regime.first",
        "conditioned on compression requires regime.first
  supersedes middle when not regime.second",
    );
    for group in ["compressed", "compressed, middle"] {
        let cycle = format!(
            "{observations}{FIRST_HOP}
scope frozen {{ check early: {group} accept chi2 <= 16 }}"
        );
        let report = Fixture::new(&cycle, CANDIDATE).run(&[]);
        assert!(
            report.diagnostics.iter().any(|diagnostic| {
                diagnostic.code.as_str() == "P0330"
                    && diagnostic.message.contains("supersession of `compressed`")
                    && diagnostic.message.contains("supersession of `middle`")
            }),
            "{:#?}",
            report.diagnostics
        );
    }

    let duplicate = format!("{OBSERVATIONS}{SCALAR}
scope frozen {{ check early: compressed accept chi2 <= 4 when direct accept chi2 <= 1 when direct accept chi2 <= 4 }}");
    let report = Fixture::new(&duplicate, CANDIDATE).run(&[]);
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.message.contains("repeated observation group")),
        "{:#?}",
        report.diagnostics
    );
}

#[test]
fn aliases_cannot_duplicate_a_replacement_budget() {
    let run = |budget: &str| {
        let observations = format!("{OBSERVATIONS}{SCALAR}");
        let referee = format!(
            "import observations (compressed as summary, direct as raw, direct as other_name)
             scope frozen {{ check early: summary accept chi2 <= 16 {budget} }}"
        );
        let candidate = format!("import observations\n{CANDIDATE}")
            .replace("  predict probe.middle = 0\n", "")
            .replace("  predict probe.anchor = x\n", "")
            .replace("  predict probe.direct = x", "  predict probe.direct = 2")
            .replace("  x in [0,4]\n", "");
        audit_with_modules(
            &[SourceFile::new("proposal.plumb", candidate)],
            &BTreeMap::from([
                (
                    "observations".into(),
                    SourceFile::with_id(FileId(1), "observations.plumb", observations),
                ),
                (
                    "referee".into(),
                    SourceFile::with_id(FileId(2), "referee.plumb", referee),
                ),
            ]),
            &MemoryStore::default(),
            "proposal",
            "frozen",
            None,
        )
    };
    let report = run("when raw accept chi2 <= 4");
    assert!(report.diagnostics.is_empty(), "{:#?}", report.diagnostics);
    outcome(&report, "early", "compared");
    let observations = &report.findings["frozen::early"].observed;
    assert_eq!(observations.len(), 1);
    assert_eq!(observations[0].symbol, "observations.direct");

    for budget in [
        "when raw, other_name accept chi2 <= 8",
        "when raw accept chi2 <= 1 when other_name accept chi2 <= 8",
    ] {
        let report = run(budget);
        assert!(
            report
                .diagnostics
                .iter()
                .any(|diag| { diag.code == plumb::syntax::diag::Code::InvalidSupersession }),
            "{report:#?}"
        );
    }
}

#[test]
fn joint_search_witness_and_fix_share_the_routed_cut() {
    for (cut, expected, verdict) in [
        ("<= 4", "compared", AuditStatus::Consistent),
        ("<= 1", "conflict", AuditStatus::Contradicted),
    ] {
        let library = format!(
            "{OBSERVATIONS}{SCALAR}
            measurement bystander : probe.middle = 0 +- 1
scope frozen {{
                check early: compressed accept chi2 <= 16 when direct accept chi2 {cut}
                check late: anchor accept chi2 <= 0
                check extra: bystander accept chi2 <= 1
            }}"
        );
        let fixture = Fixture::new(&library, CANDIDATE);
        for options in [&[][..], &["--witness"][..], &["--fix"][..]] {
            let report = fixture.audit(options);
            outcome(&report, "late", "compared");
            outcome(&report, "global_joint", expected);
            assert_eq!(report.audit_summary.as_ref().unwrap().status, verdict);
            let joint = &report.findings["frozen::global_joint"];
            assert_eq!(
                joint.measures["joint.blocks"],
                "frozen::early,frozen::late,frozen::extra"
            );
            assert_eq!(
                joint
                    .observed
                    .iter()
                    .map(|o| o.name.as_str())
                    .collect::<Vec<_>>(),
                ["direct", "anchor", "bystander"]
            );
            if options.first() != Some(&"--fix") {
                outcome(&report, "early", "compared");
                if expected == "conflict" {
                    assert_eq!(joint.measures["conflict_cores"], "anchor,direct");
                    assert_eq!(joint.measures["conflict_cores.complete"], "true");
                } else {
                    assert_eq!(joint.measures["witness.x"], "2");
                }
            } else {
                outcome(&report, "early", expected);
            }
        }
    }
}

#[test]
fn parity_checks_the_cuts_with_one_shared_gaussian_nuisance() {
    let library = r#"
assumption regime.first : RegimeApproximation
role probe.summary
role probe.direct
role probe.anchor
nuisance calibration : Dimensionless ~ gaussian(sigma = 1)
inference compressed : probe.summary = 0 +- 1 {
  conditioned on compression requires regime.first
}
measurement direct : probe.direct = 1 +- 1 {
  shared calibration along ones
  supersedes compressed when not regime.first
}
measurement anchor : probe.anchor = -1 +- 1 { shared calibration along ones }
scope frozen {
  check early: compressed accept chi2 <= 16 when direct accept chi2 <= CUT
  check late: anchor accept chi2 <= 3/5
}
"#;
    let candidate = CANDIDATE
        .replace("  predict probe.middle = 0\n", "")
        .replace("predict probe.direct = x", "predict probe.direct = x - 2")
        .replace("predict probe.anchor = x", "predict probe.anchor = x - 2");
    for (cut, expected) in [("3", "compared"), ("0.6", "conflict")] {
        let mut fixture = Fixture::new(&library.replace("CUT", cut), &candidate);
        let report = fixture.parity();
        let blocks = &report.points[0].blocks;
        assert_eq!(blocks["frozen::early"].disposition, "compared");
        assert_eq!(blocks["frozen::late"].disposition, "compared");
        assert_eq!(
            blocks["frozen::early"]
                .chi2
                .as_ref()
                .and_then(|v| v.as_str()),
            Some("1/2")
        );
        assert_eq!(blocks["frozen::global_joint"].disposition, expected);
        assert_eq!(
            blocks["frozen::global_joint"]
                .chi2
                .as_ref()
                .and_then(|v| v.as_str()),
            Some("2")
        );
        assert_eq!(
            blocks["frozen::global_joint"]
                .log_likelihood
                .as_ref()
                .and_then(|v| v.as_str()),
            Some("-1")
        );
    }
}

const BASELINE: &str = r#"
theory reference {
  param x in [0,4]
  predict probe.summary = 0 assuming regime.first
  predict probe.direct = x
  predict probe.anchor = x
}
"#;
const EXTENSION: &str = r#"
theory proposal extends reference {
  param step in [-4,4]
  override predict probe.summary = 0
  override predict probe.direct = x + step
}
"#;

#[test]
fn accommodation_refits_the_baseline_on_the_routed_observations_and_cuts() {
    for (cut, expected) in [
        ("<= 4", AuditStatus::Consistent),
        ("<= 1", AuditStatus::Accommodation),
    ] {
        let library = format!(
            "{OBSERVATIONS}{SCALAR}{BASELINE}
scope frozen {{
                baseline reference
                check early: compressed accept chi2 <= 16 when direct accept chi2 {cut}
                check late: anchor accept chi2 <= 0
            }}"
        );
        let report = Fixture::new(&library, EXTENSION).audit(&[]);
        outcome(&report, "global_joint", "compared");
        let summary = report.audit_summary.unwrap();
        assert_eq!(summary.status, expected, "{summary:#?}");
        if let Some(accommodation) = summary.accommodation {
            assert_eq!(accommodation.parameters, ["step"]);
            assert_eq!(accommodation.conflict_core, ["anchor", "direct"]);
        } else {
            assert_eq!(cut, "<= 4");
        }
    }
}

#[test]
fn accommodation_is_unresolved_when_the_baseline_lacks_the_routed_prediction() {
    let baseline = BASELINE.replace("  predict probe.direct = x\n", "");
    let library = format!(
        "{OBSERVATIONS}{SCALAR}{baseline}
scope frozen {{
  baseline reference
  check early: compressed accept chi2 <= 16 when direct accept chi2 <= 1
  check late: anchor accept chi2 <= 0
}}"
    );
    let extension = EXTENSION.replace("override predict probe.direct", "predict probe.direct");
    let report = Fixture::new(&library, &extension).audit(&[]);
    outcome(&report, "early", "compared");
    assert_eq!(report.findings["frozen::early"].observed[0].name, "direct");
    outcome(&report, "global_joint", "compared");
    let summary = report.audit_summary.unwrap();
    assert_eq!(summary.status, AuditStatus::Unresolved, "{summary:#?}");
    assert!(summary.accommodation.is_none());
    assert_eq!(summary.empirical, plumb::domain::EmpiricalResult::Agreement);
    assert_eq!(summary.coverage, plumb::domain::ScopeCoverage::Complete);
    assert_eq!(
        summary.next_action,
        plumb::domain::NextAction::ReviewBaseline
    );
    assert_eq!(
        summary.predictive_surplus.status,
        plumb::domain::SurplusStatus::Inconclusive
    );
    let assessment = &summary.predictive_surplus.baselines["reference"];
    assert_eq!(assessment.readers["step"], ["direct".to_owned()].into());
    assert!(assessment.inconclusive_parameters.contains("step"));
    assert!(assessment.possible_core.contains("direct"));
    assert!(!assessment.conflict_core.contains("direct"));
    assert!(!assessment.readers["step"].contains("compressed"));

    let restored = Fixture::new(&library.replace(&baseline, BASELINE), EXTENSION).audit(&[]);
    let restored_summary = restored.audit_summary.unwrap();
    assert_eq!(restored_summary.status, AuditStatus::Accommodation);
    assert_eq!(restored_summary.empirical, summary.empirical);
    assert_eq!(restored_summary.coverage, summary.coverage);
    assert_eq!(restored_summary.tested_domain, summary.tested_domain);
    for id in ["frozen::early", "frozen::late", "frozen::global_joint"] {
        assert_eq!(
            restored.findings[id].measures, report.findings[id].measures,
            "{id}"
        );
    }
}

#[test]
fn accommodation_is_unresolved_when_the_joint_baseline_search_is_inconclusive() {
    let reference = BASELINE
        .replace("x in [0,4]", "x in [0,4]\n  param y in [-1,1]")
        .replace(" = x", " = x + y");
    let library = format!(
        "{OBSERVATIONS}{SCALAR}{reference}
scope frozen {{
  baseline reference
  check early: compressed accept chi2 <= 16 when direct accept chi2 <= 1
  check late: anchor accept chi2 < 1
}}"
    );
    let baseline = reference
        .replace("theory reference", "theory proposal")
        .replace(" assuming regime.first", "");
    let control =
        Fixture::new(&library.replace("  baseline reference\n", ""), &baseline).audit(&[]);
    outcome(&control, "early", "compared");
    outcome(&control, "late", "compared");
    outcome(&control, "global_joint", "unresolved");

    let extension = EXTENSION.replace("x + step", "x + y + step");
    let report = Fixture::new(&library, &extension).audit(&[]);
    outcome(&report, "global_joint", "compared");
    let summary = report.audit_summary.unwrap();
    assert_eq!(summary.status, AuditStatus::Unresolved, "{summary:#?}");
    assert!(summary.accommodation.is_none());
    assert_eq!(summary.empirical, plumb::domain::EmpiricalResult::Agreement);
    assert_eq!(summary.coverage, plumb::domain::ScopeCoverage::Complete);
    assert_eq!(
        summary.next_action,
        plumb::domain::NextAction::ReviewBaseline
    );
    assert_eq!(
        summary.predictive_surplus.status,
        plumb::domain::SurplusStatus::Inconclusive
    );
    let assessment = &summary.predictive_surplus.baselines["reference"];
    assert_eq!(assessment.readers["step"], ["direct".to_owned()].into());
    assert!(assessment.inconclusive_parameters.contains("step"));
    assert!(assessment.possible_core.contains("direct"));
    assert!(!assessment.conflict_core.contains("direct"));
    assert!(!assessment.readers["step"].contains("compressed"));
}
