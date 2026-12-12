use plumb::check::Report;
use plumb::domain::{AuditStatus, ConflictKind, Disposition, Finding, Outcome};
use plumb::evaluate::num::q_from_str;
use plumb::runner::{AuditSelection, RunOptions, run_audit};
use std::fs;
use std::path::Path;

const OKLO: &str = "nuclear/oklo_alpha.plumb";
const NEUTRINO: &str = "neutrino/extended_cosmology.plumb";
const NA64: &str = "particle/na64_mu.plumb";

fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

fn audit_example(path: &str, theory: &str, scope: &str) -> Report {
    let source = fs::read_to_string(root().join("examples").join(path)).unwrap();
    let (candidate, _) = source.split_once("\ncompare ").unwrap();
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("candidate.plumb");
    fs::write(&entry, candidate).unwrap();
    run_audit(
        &entry,
        AuditSelection {
            theory: Some(theory),
            scope: Some(scope),
            witness: None,
        },
        RunOptions {
            std_root: Some(&root().join("std")),
            ..RunOptions::default()
        },
    )
    .unwrap()
    .report
}

#[track_caller]
fn between(finding: &Finding, key: &str, lo: &str, hi: &str) {
    let value = q_from_str(&finding.measures[key].as_interval().unwrap().lo).unwrap();
    assert!(
        q_from_str(lo).unwrap() < value && value < q_from_str(hi).unwrap(),
        "{}: {key} = {value} outside ({lo}, {hi})",
        finding.obligation_id
    );
}

#[track_caller]
fn conflict(finding: &Finding, expected: ConflictKind) {
    assert!(
        matches!(
            &finding.disposition,
            Disposition::Evaluated {
                outcome: Outcome::Conflict { kind, .. }
            } if *kind == expected
        ),
        "{finding:?}"
    );
}

#[test]
fn frozen_scopes_run_with_one_shared_candidate_per_epoch_or_ordering() {
    for (path, theory, scope) in [
        (OKLO, "oklo_constant_alpha", "std.nuclear.oklo_sm149"),
        (
            NEUTRINO,
            "cpl_normal",
            "std.neutrino.extended_cosmology.normal",
        ),
        (
            NEUTRINO,
            "cpl_inverted",
            "std.neutrino.extended_cosmology.inverted",
        ),
    ] {
        let report = audit_example(path, theory, scope);
        assert_eq!(
            report.audit_summary.unwrap().status,
            AuditStatus::Consistent,
            "{:?}",
            report.findings
        );
        assert_eq!(
            report.findings[&format!("{scope}::global_joint")]
                .disposition
                .class_key(),
            "compared"
        );
    }
    let scope = "std.nuclear.oklo_sm149";
    let fast = audit_example(OKLO, "oklo_fast_linear_alpha", scope);
    assert_eq!(
        fast.audit_summary.unwrap().status,
        AuditStatus::Contradicted
    );
    let reactor = &fast.findings[&format!("{scope}::reactor")];
    conflict(reactor, ConflictKind::CertifiedEnclosure);
    between(reactor, "chi2_min", "43.39", "43.40");
}

#[test]
fn na64_companion_scopes_check_g_minus_two_and_ccfr() {
    for (branch, status, muon_verdict) in [
        ("wp25", AuditStatus::Consistent, "compared"),
        ("wp20", AuditStatus::Contradicted, "conflict"),
    ] {
        let theory = format!("{branch}_zero_coupling");
        let scope = format!("std.particle.na64_mu.{branch}");
        let report = audit_example(NA64, &theory, &scope);
        assert_eq!(report.audit_summary.unwrap().status, status);
        let trident = &report.findings[&format!("{scope}::trident")];
        assert_eq!(trident.disposition.class_key(), "compared");
        assert_eq!(trident.measures["chi2"], "81/196");
        let muon = &report.findings[&format!("{scope}::muon")];
        assert_eq!(muon.disposition.class_key(), muon_verdict);
        let joint = &report.findings[&format!("{scope}::global_joint")];
        assert_eq!(
            joint.measures["joint.blocks"],
            format!("{scope}::muon,{scope}::trident")
        );
    }
}
