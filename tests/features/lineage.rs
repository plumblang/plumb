mod inputs;

use super::cli;
use plumb::check::lineage::{ControlRelation, FitRelation, Study};
use plumb::check::{MemoryStore, audit_with_modules, check_with_modules};
use plumb::domain::verdict::AuditObservation;
use plumb::domain::{AuditStatus, CoverageMatrix, ExecutionState, Receipt};
use plumb::evidence::{ReceiptMetadata, build_receipt, sha256_hex};
use plumb::runner::{
    AuditSelection, RunOptions, check_lock_dir, lock_dir, run_audit, validate_dir_with_options,
};
use plumb::syntax::canonical::canonical_module;
use plumb::syntax::parser::{dump, format, parse};
use plumb::syntax::span::{FileId, SourceFile};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::fs;

const STUDY: &str = r#"study sample {
  datasets ["beam", "3rd", "flow", "sky"]
  source archive pin "urn:experiment:2025-02-13#table-4"
  fit point from archive uses ["beam", "3rd"]
  identity lab.sensor = ["beam"]
  identity lab.flow = ["flow"]
  identity lab.sky = ["sky"]
  identity benchmark.same = ["sky"]
  identity benchmark.pair = ["3rd", "beam"]
  identity survey.empty = []
  reviewed lab.sensor
  reviewed lab.flow
  reviewed lab.sky
  reviewed lab.other
}
"#;

fn study() -> Study {
    parse_study(STUDY)
}

fn parse_study(source: &str) -> Study {
    let parsed = parse(&SourceFile::new("study.plumb", source));
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    Study::resolve(parsed.module.study.as_ref().unwrap()).unwrap()
}

fn audit(prediction: i32, with_study: bool) -> Receipt {
    let mut modules = BTreeMap::from([(
        "lab".into(),
        SourceFile::with_id(
            FileId(1),
            "lab.plumb",
            "role demo.reading\nmeasurement sensor: demo.reading = 0 +- 1\nscope frozen { check reading: sensor accept chi2 <= 4 }",
        ),
    )]);
    if with_study {
        modules.insert(
            "study".into(),
            SourceFile::with_id(FileId(2), "study.plumb", STUDY),
        );
    }
    let source = format!("theory trial {{ predict demo.reading = {prediction} }}");
    let report = audit_with_modules(
        &[SourceFile::new("trial.plumb", &source)],
        &modules,
        &MemoryStore::default(),
        "trial",
        "frozen",
        None,
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    build_receipt(
        ReceiptMetadata {
            predecessor_attempt_id: None,
            audit: None,
            workspace_lock_sha256: None,
            target: "trial.plumb".into(),
            std_lock_sha256: "a".repeat(64),
            inputs_sha256: sha256_hex(source.as_bytes()),
            execution: ExecutionState::Completed,
        },
        report.to_audit_body(None),
    )
    .unwrap()
}

fn observation(name: &str) -> AuditObservation {
    AuditObservation {
        name: name.into(),
        symbol: format!("lab.{name}"),
        lineage: Default::default(),
    }
}

fn conflict(block: &str, members: &[&str], groups: Option<&str>) -> Receipt {
    static BASE: std::sync::OnceLock<Receipt> = std::sync::OnceLock::new();
    let mut receipt = BASE.get_or_init(|| audit(10, false)).clone();
    let body = &mut receipt.body;
    let mut finding = body.findings.remove("frozen::reading").unwrap();
    finding.obligation_id = format!("frozen::{block}");
    finding.observed = members.iter().map(|name| observation(name)).collect();
    finding.measures.clear();
    if let Some(groups) = groups {
        finding
            .measures
            .insert("conflict_cores".into(), groups.into());
    }
    body.coverage = CoverageMatrix::from_findings(std::slice::from_ref(&finding));
    body.audit_summary.as_mut().unwrap().conflicts = vec![finding.obligation_id.clone()];
    body.findings = BTreeMap::from([(finding.obligation_id.clone(), finding)]);
    receipt
}

fn member(receipt: &mut Receipt) -> &mut AuditObservation {
    &mut receipt.body.findings.values_mut().next().unwrap().observed[0]
}

#[test]
fn named_audits_bind_their_published_fit_even_when_the_operator_omits_it() {
    let mut trial = audit(10, true);
    trial.body.audit_summary.as_mut().unwrap().experiment =
        Some(plumb::domain::verdict::ExperimentRecord {
            name: "published_point".into(),
            theory: "trial".into(),
            free_parameters: Default::default(),
            witness_sha256: None,
            published_fit: Some("point".into()),
        });
    let result = study().analyze(&trial, None, None).unwrap();
    assert_eq!(result.fit_id.as_deref(), Some("point"));
    assert!(study().analyze(&trial, None, Some("other")).is_err());
    trial
        .body
        .audit_summary
        .as_mut()
        .unwrap()
        .experiment
        .as_mut()
        .unwrap()
        .published_fit = None;
    assert!(study().analyze(&trial, None, Some("point")).is_err());
    assert!(
        study()
            .analyze(&trial, None, None)
            .unwrap()
            .fit_id
            .is_none()
    );
}

#[test]
fn study_is_standalone_contextual_and_has_no_referee_authority() {
    let pass = audit(0, true);
    assert_eq!(
        pass.body.audit_summary.as_ref().unwrap().status,
        AuditStatus::Consistent
    );
    assert_eq!(pass.body, audit(0, false).body);
    assert_eq!(audit(10, true).body, audit(10, false).body);
    let result = study().analyze(&pass, None, Some("point")).unwrap();
    assert_eq!(result.audit_status, AuditStatus::Consistent);
    assert!(result.conflict_lineage.is_empty());
    assert_eq!(result.fit_id.as_deref(), Some("point"));

    let src = SourceFile::new("study.plumb", STUDY);
    let parsed = parse(&src);
    assert!(parsed.module.items.is_empty() && parsed.module.imports.is_empty());
    let report = check_with_modules(
        std::slice::from_ref(&src),
        &BTreeMap::new(),
        &MemoryStore::default(),
    );
    assert!(
        report.diagnostics.is_empty()
            && report.findings.is_empty()
            && report.audit_summary.is_none()
    );
    let importer = SourceFile::with_id(FileId(1), "importer.plumb", "import study (point)");
    let report = check_with_modules(
        &[importer],
        &BTreeMap::from([("study".into(), src)]),
        &MemoryStore::default(),
    );
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.message.contains("point"))
    );
    assert!(
        parse(&SourceFile::new("example.plumb", "def study = 1"))
            .diagnostics
            .is_empty()
    );
    for text in [
        format!("{STUDY}scope forged {{}}"),
        format!("import lab\n{STUDY}"),
        format!("{STUDY}{STUDY}"),
        "study x { grants lab.magic }".into(),
        "study x { audit trial against frozen }".into(),
        "study x { identity lab.flow = [\"flow\"]".into(),
    ] {
        assert!(
            !parse(&SourceFile::new("bad.plumb", &text))
                .diagnostics
                .is_empty(),
            "{text}"
        );
    }
}

#[test]
fn formatting_preserves_comments_semantics_and_lock_pins() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("study.plumb");
    let src = SourceFile::new(
        "study.plumb",
        r#"-- heading
study sample{ -- inventory
datasets ["beam", -- partial sample
"3rd"]
fit point from archive uses ["beam","3rd"] -- selection
source archive pin -- exact reference
"urn:experiment:2025-02-13#table-4"
identity lab.sensor=["beam"] -- alias
identity survey.empty = [ -- reviewed neutral
]
reviewed lab.sensor
-- final entry
} -- end
"#,
    );
    let parsed = parse(&src);
    assert!(parsed.diagnostics.is_empty());
    let formatted = format(&parsed.module, &src);
    let next = SourceFile::new(&src.name, &formatted);
    let reparsed = parse(&next);
    assert!(reparsed.diagnostics.is_empty(), "{formatted}");
    assert_eq!(format(&reparsed.module, &next), formatted);
    assert_eq!(dump(&parsed.module), dump(&reparsed.module));
    assert_eq!(
        canonical_module(&parsed.module),
        canonical_module(&reparsed.module)
    );
    for span in parsed.module.comments {
        assert_eq!(formatted.matches(src.slice(span)).count(), 1, "{formatted}");
    }
    fs::write(&path, &formatted).unwrap();
    fs::write(
        dir.path().join("ordinary.plumb"),
        "claim test: 1 == 1 by exact_rational",
    )
    .unwrap();
    let (_, lock) = lock_dir(dir.path()).unwrap();
    assert_eq!(
        lock.modules["study"].sha256,
        sha256_hex(formatted.as_bytes())
    );
    assert!(lock.modules["study"].artifacts.is_empty());
    check_lock_dir(dir.path()).unwrap();
    let summary = validate_dir_with_options(dir.path(), false, true).unwrap();
    assert_eq!((summary.modules, summary.findings), (2, 1));
    fs::write(&path, formatted.replace("2025-02-13", "2025-02-14")).unwrap();
    assert!(check_lock_dir(dir.path()).is_err());
}

#[test]
fn ordinary_check_rejects_bad_study_references_and_duplicates() {
    for (extra, message) in [
        (r#"datasets ["beam"]"#, "duplicate dataset"),
        (r#"datasets [""]"#, "invalid dataset"),
        (r#"source other pin " ""#, "invalid source pin"),
        (r#"source archive pin "urn:other""#, "duplicate source"),
        (
            r#"fit point from archive uses ["sky"]"#,
            "duplicate published fit",
        ),
        (r#"fit typo from missing uses ["sky"]"#, "unknown source"),
        (
            r#"fit typo from archive uses ["missing"]"#,
            "unknown dataset",
        ),
        (
            r#"fit typo from archive uses ["sky", "sky"]"#,
            "duplicate dataset",
        ),
        (r#"identity lab.x = ["beam", "beam"]"#, "duplicate dataset"),
        (r#"identity lab.sky = []"#, "duplicate identity"),
        (r#"identity lab.x = ["phantom"]"#, "unknown dataset"),
        ("reviewed lab.sensor", "duplicate reviewed observation"),
        (r#"fit typo from archive uses []"#, "expected a string"),
        (r#"source absent "unmarked""#, "expected `pin`"),
        ("unknown lab.sensor", "expected `datasets`"),
    ] {
        let input = STUDY.replace('}', &format!("{extra}\n}}"));
        let report = check_with_modules(
            &[SourceFile::new("study.plumb", input)],
            &BTreeMap::new(),
            &MemoryStore::default(),
        );
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.message.contains(message)),
            "{extra} {:?}",
            report.diagnostics
        );
    }
    assert!(
        study()
            .analyze(&audit(0, false), None, Some("unknown"))
            .is_err()
    );
}

fn one(receipt: &Receipt, control: Option<&Receipt>) -> plumb::check::lineage::ConflictLineage {
    let mut result = study().analyze(receipt, control, Some("point")).unwrap();
    assert_eq!(result.audit_status, AuditStatus::Contradicted);
    assert_eq!(result.conflict_lineage.len(), 1);
    result.conflict_lineage.pop().unwrap()
}

fn locked_audit(root: &std::path::Path, scope: &str) -> Receipt {
    let result = run_audit(
        &root.join("trial.plumb"),
        AuditSelection {
            theory: Some("trial"),
            scope: Some(scope),
            witness: None,
        },
        RunOptions {
            cache: false,
            locked: true,
            offline: true,
            ..RunOptions::default()
        },
    )
    .unwrap();
    assert!(
        result.report.diagnostics.is_empty(),
        "{:?}",
        result.report.diagnostics
    );
    assert_eq!(
        result.report.audit_summary.unwrap().status,
        AuditStatus::Contradicted,
        "{:?}",
        result.report.findings
    );
    result.receipt
}

#[test]
fn local_observations_require_compatible_sources_even_if_study_families_match() {
    let run = |role: &str, unit: &str| {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        fs::write(
            root.join("lab.plumb"),
            format!(
                "role {role}: {unit}
measurement flow: {role} = 0 +- 1 {unit}
scope lab.first {{ check sample: flow accept chi2 <= 4 }}
scope lab.second {{ check sample: flow accept chi2 <= 4 }}"
            ),
        )
        .unwrap();
        fs::write(
            root.join("trial.plumb"),
            format!("theory trial {{ predict {role} = 4 {unit} }}"),
        )
        .unwrap();
        lock_dir(root).unwrap();
        ["lab.first", "lab.second"].map(|scope| locked_audit(root, scope))
    };
    let [mut subject, mut same] = run("distance", "m");
    let [foreign, _] = run("duration", "s");
    assert_ne!(
        subject.envelope.workspace_lock_sha256,
        foreign.envelope.workspace_lock_sha256
    );
    assert_ne!(subject.envelope.inputs_sha256, same.envelope.inputs_sha256);
    assert_eq!(
        one(&subject, Some(&same)).control_relation,
        ControlRelation::ControlTension
    );
    let core = one(&subject, Some(&foreign));
    assert_eq!(core.control_relation, ControlRelation::Unknown);
    assert_eq!(core.unrelated_to_fit_and_control, None);
    same.envelope.workspace_lock_sha256 = None;
    for lock in [subject.envelope.workspace_lock_sha256.clone(), None] {
        subject.envelope.workspace_lock_sha256 = lock;
        assert_eq!(
            one(&subject, Some(&same)).control_relation,
            ControlRelation::Unknown
        );
    }
    let mut unrelated = conflict("block", &["sky"], None);
    unrelated
        .envelope
        .std_lock_sha256
        .clone_from(&subject.envelope.std_lock_sha256);
    unrelated.envelope.workspace_lock_sha256 = foreign.envelope.workspace_lock_sha256;
    assert_eq!(
        one(&subject, Some(&unrelated)).control_relation,
        ControlRelation::Unknown
    );
}

#[test]
fn standard_observations_still_match_across_workspaces() {
    let run = |prediction: &str| {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        fs::write(root.join("trial.plumb"), format!(
            "theory trial {{ predict gravity.ppn_gamma_minus_one = {prediction} assuming regime.ppn_metric }}",
        )).unwrap();
        lock_dir(root).unwrap();
        locked_audit(root, "std.gravity.cassini")
    };
    let first = run("1e-4");
    let second = run("-1e-4");
    assert_ne!(
        first.envelope.workspace_lock_sha256,
        second.envelope.workspace_lock_sha256
    );
    assert_eq!(
        one(&first, Some(&second)).control_relation,
        ControlRelation::ControlTension
    );
}

#[test]
fn shared_data_overrides_unknowns_but_an_outside_fit_needs_every_identity() {
    let control = conflict("block", &["sky"], None);
    let known = conflict("block", &["flow"], None);
    let core = one(&known, Some(&control));
    assert_eq!(core.fit_relation, FitRelation::OutsideFit);
    assert_eq!(core.control_relation, ControlRelation::OutsideControl);
    assert_eq!(core.unrelated_to_fit_and_control, Some(true));

    for field in [
        "origins",
        "tags",
        "definitions",
        "fits",
        "tables",
        "releases",
        "objects",
    ] {
        let mut receipt = known.clone();
        let set = |obs: &mut AuditObservation, key: &str| {
            let lineage = &mut obs.lineage;
            match field {
                "origins" => {
                    lineage.origins.insert(key.into());
                }
                "tags" => {
                    lineage.tags.insert(key.into());
                }
                "definitions" => {
                    lineage.definitions.insert(key.into());
                }
                "fits" => {
                    lineage.fits.insert(key.replace('.', "::"));
                }
                "tables" => {
                    lineage.tables.insert(key.into(), None);
                }
                "releases" => {
                    lineage.releases.insert(key.into(), None);
                }
                "objects" => {
                    lineage
                        .objects
                        .insert(key.into(), Some(["17".into()].into()));
                }
                _ => unreachable!(),
            }
        };
        set(member(&mut receipt), "survey.empty");
        assert_eq!(
            one(&receipt, Some(&control)).unrelated_to_fit_and_control,
            Some(true)
        );
        set(member(&mut receipt), "survey.unlisted");
        let core = one(&receipt, Some(&control));
        assert_eq!(core.fit_relation, FitRelation::Unknown);
        assert_eq!(core.control_relation, ControlRelation::Unknown);
        assert_eq!(core.unrelated_to_fit_and_control, None);
        set(member(&mut receipt), "benchmark.pair");
        let core = one(&receipt, Some(&control));
        assert_eq!(core.fit_relation, FitRelation::SharesFitInputs);
        assert_eq!(core.shared_families, ["3rd".into(), "beam".into()].into());
        assert_eq!(core.unrelated_to_fit_and_control, Some(false));
    }
    let mut unreviewed = conflict("block", &["new"], None);
    member(&mut unreviewed)
        .lineage
        .origins
        .insert("lab.flow".into());
    assert_eq!(one(&unreviewed, None).fit_relation, FitRelation::Unknown);
    let mut empty = conflict("block", &["other"], None);
    member(&mut empty)
        .lineage
        .objects
        .insert("survey.empty".into(), None);
    assert_eq!(one(&empty, None).fit_relation, FitRelation::Unknown);
    let mixed = conflict("global_joint", &["other", "flow"], Some("flow, other"));
    assert_eq!(
        one(&mixed, Some(&control)).fit_relation,
        FitRelation::Unknown
    );
}

#[test]
fn control_tension_requires_one_containing_core_and_outranks_other_overlap() {
    let point = conflict("block", &["sky"], None);
    let control = conflict(
        "global_joint",
        &["sky", "flow", "sensor"],
        Some("flow,sky; sensor"),
    );
    let core = one(&point, Some(&control));
    assert_eq!(core.control_relation, ControlRelation::ControlTension);
    assert_eq!(core.fit_relation, FitRelation::OutsideFit);
    assert_eq!(core.unrelated_to_fit_and_control, Some(false));
    let mixed = conflict("global_joint", &["sky", "sensor"], Some("sky, sensor"));
    assert_eq!(
        one(&mixed, Some(&control)).control_relation,
        ControlRelation::SharesControlData
    );
    let mut different = conflict("block", &["other"], None);
    member(&mut different)
        .lineage
        .tags
        .insert("benchmark.same".into());
    let core = one(&different, Some(&control));
    assert_eq!(core.control_relation, ControlRelation::SharesControlData);
    assert_eq!(core.unrelated_to_fit_and_control, Some(false));

    let mut control = conflict(
        "global_joint",
        &["flow", "other", "sky"],
        Some("flow; other,sky"),
    );
    member(&mut control)
        .lineage
        .tags
        .insert("benchmark.same".into());
    assert_eq!(
        one(&point, Some(&control)).control_relation,
        ControlRelation::ControlTension
    );
    let absent = study().analyze(&point, Some(&control), None).unwrap();
    assert!(absent.fit_id.is_none() && absent.fit_source.is_none());
    assert_eq!(
        absent.conflict_lineage[0].fit_relation,
        FitRelation::NoPublishedPoint
    );
    assert_eq!(
        absent.conflict_lineage[0].unrelated_to_fit_and_control,
        None
    );
}

#[test]
fn missing_inconclusive_or_unqualified_control_cannot_prove_independence() {
    let point = conflict("block", &["flow"], None);
    for control in [
        None,
        Some(audit(0, false)),
        Some(conflict("global_joint", &["sky"], None)),
        Some(conflict(
            "global_joint",
            &["sky", "other"],
            Some("sky;other"),
        )),
    ] {
        let core = one(&point, control.as_ref());
        assert_eq!(core.control_relation, ControlRelation::Unknown);
        assert_eq!(core.unrelated_to_fit_and_control, None);
    }
    let not_independent = one(&conflict("block", &["sensor"], None), None);
    assert_eq!(not_independent.unrelated_to_fit_and_control, Some(false));
}

#[test]
fn outside_control_needs_all_conflicts_localized_and_all_cores_resolved() {
    let subject = conflict("block", &["flow"], None);
    let shared = conflict("block", &["sky"], None);
    let mut control = conflict("global_joint", &["sky", "flow"], Some("sky"));
    let measure = |r: &mut Receipt, key: &str, value: &str| {
        r.body
            .findings
            .values_mut()
            .next()
            .unwrap()
            .measures
            .insert(key.into(), value.to_owned().into());
    };
    let incomplete = |r: &Receipt| {
        let core = one(&subject, Some(r));
        assert_eq!(core.fit_relation, FitRelation::OutsideFit);
        assert_eq!(core.control_relation, ControlRelation::Unknown);
        assert_eq!(core.unrelated_to_fit_and_control, None);
        assert_eq!(
            one(&shared, Some(r)).control_relation,
            ControlRelation::ControlTension
        );
    };
    incomplete(&control);
    measure(&mut control, "conflict_cores.complete", "false");
    incomplete(&control);
    measure(&mut control, "conflict_cores.complete", "true");
    assert_eq!(
        one(&subject, Some(&control)).unrelated_to_fit_and_control,
        Some(true)
    );
    for (key, value) in [
        ("conflict_cores", "sky; missing,flow"),
        ("conflict_cores", "sky; "),
        ("conflict_core", "missing"),
        ("conflict_cores.complete", "uncertain"),
        ("conflict_core.exhausted_cap", "max_conflict_cores"),
    ] {
        let mut partial = control.clone();
        measure(&mut partial, key, value);
        incomplete(&partial);
    }
    let mut partial = control.clone();
    partial.body.audit_summary.as_mut().unwrap().coverage =
        plumb::domain::ScopeCoverage::Incomplete;
    incomplete(&partial);
    let mut missing = control.clone();
    missing
        .body
        .audit_summary
        .as_mut()
        .unwrap()
        .conflicts
        .push("frozen::extra".into());
    incomplete(&missing);
    let unlocalized = conflict("extra", &["sky", "flow"], None);
    missing.body.findings.extend(unlocalized.body.findings);
    missing.body.coverage =
        CoverageMatrix::from_findings(&missing.body.findings.values().cloned().collect::<Vec<_>>());
    incomplete(&missing);
    let mut single = shared.clone();
    measure(&mut single, "conflict_cores.complete", "false");
    incomplete(&single);
}

#[test]
fn a_nonminimal_joint_fallback_does_not_attribute_its_extra_members() {
    let subject = conflict("block", &["flow"], None);
    let mut control = conflict("global_joint", &["sky", "flow"], Some(""));
    let measures = &mut control.body.findings.values_mut().next().unwrap().measures;
    measures.insert("conflict_core".into(), "sky,flow".into());
    measures.insert("conflict_core.minimal".into(), "unproved".into());
    measures.insert("conflict_cores.complete".into(), "false".into());
    assert_eq!(
        one(&subject, Some(&control)).control_relation,
        ControlRelation::Unknown
    );
}

#[test]
fn only_complete_reported_cores_count_and_members_remain_joint() {
    let mut receipt = conflict(
        "global_joint",
        &["sky", "sensor", "flow"],
        Some("sky, flow; sensor; flow,sky; missing,sky"),
    );
    let finding = receipt.body.findings.values_mut().next().unwrap();
    finding
        .measures
        .insert("conflict_core".into(), "sky,flow".into());
    let records = study()
        .analyze(&receipt, None, Some("point"))
        .unwrap()
        .conflict_lineage;
    assert_eq!(records.len(), 2);
    assert_eq!(
        records[0].observations,
        ["lab.flow".into(), "lab.sky".into()].into()
    );
    assert_eq!(records[0].fit_relation, FitRelation::OutsideFit);
    assert_eq!(records[1].observations, ["lab.sensor".into()].into());
    assert_eq!(records[1].fit_relation, FitRelation::SharesFitInputs);
    let mut primary = conflict("global_joint", &["sky", "flow", "sensor"], None);
    let measures = &mut primary.body.findings.values_mut().next().unwrap().measures;
    measures.insert("conflict_core".into(), "flow,sky".into());
    measures.insert("conflict_core.size".into(), "2".into());
    assert_eq!(one(&primary, None), records[0]);
    let mut other_status = conflict("block", &["flow"], None);
    other_status.body.audit_summary.as_mut().unwrap().status = AuditStatus::Incomplete;
    for receipt in [
        other_status,
        conflict("global_joint", &["sky"], None),
        conflict("global_joint", &["sky", "flow"], None),
        conflict("block", &["sky", "flow"], None),
        conflict("block", &["sky"], Some("sky,missing")),
        conflict("global_joint", &[], Some("flow,sky")),
    ] {
        assert!(
            study()
                .analyze(&receipt, None, Some("point"))
                .unwrap()
                .conflict_lineage
                .is_empty()
        );
    }
}

#[test]
fn cli_reads_strict_receipts_is_deterministic_and_writes_nothing() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path();
    let study_file = path.join("study.plumb");
    let file = path.join("receipt.json");
    let audit = audit(10, false);
    let bytes = serde_json::to_string(&audit).unwrap();
    fs::write(&study_file, STUDY).unwrap();
    fs::write(&file, &bytes).unwrap();
    let inventory = cli(path, &["lineage", "study.plumb", "--json"]);
    assert!(inventory.status.success(), "{inventory:?}");
    let listing: Value = serde_json::from_slice(&inventory.stdout).unwrap();
    assert_eq!(listing["fits"]["point"]["datasets"], json!(["3rd", "beam"]));
    assert_eq!(listing["study_sha256"], sha256_hex(STUDY.as_bytes()));
    assert_eq!(listing["reviewed"].as_array().unwrap().len(), 4);
    assert!(
        !cli(path, &["lineage", "study.plumb", "--fit", "point"])
            .status
            .success()
    );
    let args = [
        "lineage",
        "study.plumb",
        "--receipt",
        "receipt.json",
        "--json",
    ];
    let command = |extra: &[&str]| cli(path, &[&args[..], extra].concat());
    let selected = ["--control", "receipt.json", "--fit", "point"];
    let run = command(&selected);
    assert!(run.status.success(), "{run:?}");
    assert_eq!(command(&selected).stdout, run.stdout);
    assert_eq!(
        serde_json::from_slice::<Value>(&run.stdout).unwrap(),
        json!({
            "study": "sample", "study_sha256": sha256_hex(STUDY.as_bytes()),
            "receipt_attempt_id": audit.envelope.attempt_id, "control_attempt_id": audit.envelope.attempt_id,
            "audit_status": "contradicted", "fit_id": "point", "fit_source": "urn:experiment:2025-02-13#table-4",
            "conflict_lineage": [{
                "observations": ["lab.sensor"], "shared_families": ["beam"],
                "control_relation": "control_tension", "fit_relation": "shares_fit_inputs",
                "unrelated_to_fit_and_control": false
            }]
        })
    );
    let unselected: Value = serde_json::from_slice(&command(&[]).stdout).unwrap();
    assert!(unselected["fit_id"].is_null() && unselected["fit_source"].is_null());
    assert_eq!(
        unselected["conflict_lineage"][0]["fit_relation"],
        "no_published_point"
    );
    assert_eq!(
        unselected["conflict_lineage"][0]["control_relation"],
        "unknown"
    );
    assert!(unselected["conflict_lineage"][0]["unrelated_to_fit_and_control"].is_null());
    assert_eq!(fs::read_to_string(&file).unwrap(), bytes);
    assert_eq!(fs::read_to_string(&study_file).unwrap(), STUDY);
    assert_eq!(fs::read_dir(path).unwrap().count(), 2);

    let refuses = |extra: &[&str], message: &str| {
        let out = command(extra);
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        let error: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(error["status"], "error");
        assert!(
            error["message"].as_str().unwrap().contains(message),
            "{error}"
        );
        assert!(error.get("conflict_lineage").is_none());
    };
    refuses(&["--fit", "absent"], "unknown published fit");
    for (malformed, message) in [
        (bytes.replacen('{', r#"{"extra":0,"#, 1), "unknown field"),
        (
            bytes.replacen('{', r#"{"body":{},"#, 1),
            "duplicate JSON key",
        ),
        (
            bytes.replace("lab.sensor", "lab.tampered"),
            "receipt digest mismatch",
        ),
        ("{}".into(), "missing field"),
    ] {
        fs::write(path.join("bad.json"), &malformed).unwrap();
        refuses(&["--control", "bad.json"], message);
        fs::write(&file, malformed).unwrap();
        refuses(&[], message);
        fs::write(&file, &bytes).unwrap();
    }
    fs::write(&study_file, "def study = 1").unwrap();
    refuses(&[], "standalone");
    fs::write(&study_file, STUDY.replace("from archive", "from typo")).unwrap();
    refuses(&[], "unknown source");
}

#[test]
fn inconsistent_or_incomplete_audits_are_refused_even_as_controls() {
    let point = conflict("block", &["flow"], None);
    let reject = |bad: Receipt| {
        assert!(study().analyze(&point, Some(&bad), Some("point")).is_err());
        assert!(study().analyze(&bad, None, Some("point")).is_err());
    };
    reject(conflict("block", &["flow", "flow"], None));
    reject(conflict("block", &["flow"], Some("flow,flow")));
    for (core, size) in [(Some("flow"), "2"), (None, "invalid")] {
        let mut bad = point.clone();
        let measures = &mut bad.body.findings.values_mut().next().unwrap().measures;
        if let Some(core) = core {
            measures.insert("conflict_core".into(), core.into());
        }
        measures.insert("conflict_core.size".into(), size.into());
        reject(bad);
    }
    let mut bad = point.clone();
    bad.body.audit_summary = None;
    reject(bad);
    let mut bad = point.clone();
    bad.body.scope_id = None;
    reject(bad);
    let mut bad = point.clone();
    bad.envelope.execution = ExecutionState::NotRun;
    reject(bad);
    let mut bad = point.clone();
    bad.body.coverage.total_obligations += 1;
    reject(bad);
    let mut bad = point.clone();
    bad.body.findings.values_mut().next().unwrap().obligation_id = "another".into();
    reject(bad);
    let mut bad = point.clone();
    bad.body.findings.values_mut().next().unwrap().execution = ExecutionState::NotRun;
    reject(bad);
    let mut bad = point.clone();
    bad.envelope.std_lock_sha256 = "f".repeat(64);
    assert!(study().analyze(&point, Some(&bad), None).is_err());
    let mut bad = point.clone();
    member(&mut bad)
        .lineage
        .tags
        .insert("benchmark.pair".into());
    assert!(study().analyze(&point, Some(&bad), None).is_err());
}
