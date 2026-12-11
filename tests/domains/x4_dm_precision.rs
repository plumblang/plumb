use plumb::check::Report;
use plumb::domain::{AuditStatus, ConflictKind, Disposition, Finding, Outcome, RefusalReason};
use plumb::evaluate::num::q_from_str;
use plumb::runner::{AuditSelection, RunOptions, run_audit};
use std::fs;
use std::path::{Path, PathBuf};

fn example(relative: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("examples")
        .join(relative)
}

fn audited(relative: &str, theory: &str, scope: &str) -> Report {
    let source = fs::read_to_string(example(relative)).unwrap();
    audit_source(&source, theory, scope)
}

fn audit_source(source: &str, theory: &str, scope: &str) -> Report {
    let (candidates, _) = source.split_once("\ncompare ").unwrap();
    let scratch = tempfile::tempdir().unwrap();
    let path = scratch.path().join("candidate.plumb");
    fs::write(&path, candidates).unwrap();
    let report = run_audit(
        &path,
        AuditSelection {
            theory: Some(theory),
            scope: Some(scope),
            witness: None,
        },
        RunOptions::default(),
    )
    .unwrap()
    .report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    report
}

fn conflicts(finding: &Finding) {
    assert!(
        matches!(
            finding.disposition,
            Disposition::Evaluated {
                outcome: Outcome::Conflict {
                    kind: ConflictKind::DeclaredBudgetExceeded,
                    ..
                }
            }
        ),
        "{:?}",
        finding.disposition
    );
}

fn measure_encloses(finding: &Finding, key: &str, expected: &str) {
    let lo = q_from_str(&finding.measures[&format!("{key}.lo")]).unwrap();
    let hi = q_from_str(&finding.measures[&format!("{key}.hi")]).unwrap();
    let expected = q_from_str(expected).unwrap();
    assert!(
        lo <= expected && expected <= hi,
        "{}: {key}",
        finding.obligation_id
    );
}

#[test]
fn lya_forest_thermal_structure_scope_audits_pass_and_conflict() {
    let relative = "astroparticle/dm/lya_forest.plumb";
    let scope = "std.astroparticle.dm.lya_forest.thermal_structure";
    let audit = audited(relative, "warm_thermal_structure", scope);
    let density = &audit.findings[&format!("{scope}::cmb_abundance")];
    let cutoff = &audit.findings[&format!("{scope}::forest_cutoff")];
    assert_eq!(density.disposition.class_key(), "compared");
    assert_eq!(cutoff.disposition.class_key(), "compared");
    measure_encloses(cutoff, "predicted", "143/175");
    let joint = &audit.findings[&format!("{scope}::global_joint")];
    assert_eq!(joint.disposition.class_key(), "conditional_result");
    assert_eq!(
        joint.measures["joint.endpoints"],
        format!("{scope}::forest_cutoff")
    );
    assert!(audit.coverage.joint_excluded.is_empty());

    let lighter = audited(relative, "lower_mass_thermal_structure", scope);
    assert_eq!(
        lighter.audit_summary.unwrap().status,
        AuditStatus::Contradicted
    );
    assert_eq!(
        lighter.findings[&format!("{scope}::cmb_abundance")]
            .disposition
            .class_key(),
        "compared",
    );
    conflicts(&lighter.findings[&format!("{scope}::forest_cutoff")]);
}

#[test]
fn lz_absorption_hidden_photon_precision_scope_audits_joint_blocks() {
    let relative = "astroparticle/dm/electron_absorption.plumb";
    let scope = "std.astroparticle.dm.electron_absorption.hidden_photon_precision";
    let audit = audited(relative, "hidden_photon_precision_point", scope);
    for label in ["xenon_absorption", "trap_anomaly"] {
        let finding = &audit.findings[&format!("{scope}::{label}")];
        assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
    }
    let recoil = &audit.findings[&format!("{scope}::recoil_alpha")];
    assert!(matches!(
        &recoil.disposition,
        Disposition::Blocked { reason: RefusalReason::CircularCalibration, detail, .. }
            if detail.contains("wp25_rb_inverse_alpha_centre")
    ));
    assert!(!recoil.measures.contains_key("chi2"));

    // A deliberately coarse trial point exercises both precision blocks independently.
    let independent = fs::read_to_string(example(relative)).unwrap().replace(
        "def inverse_alpha = wp25_rb_inverse_alpha_centre",
        "def inverse_alpha = 137.036",
    );
    let audit = audit_source(&independent, "hidden_photon_precision_point", scope);
    for label in ["recoil_alpha", "trap_anomaly", "global_joint"] {
        assert!(matches!(
            audit.findings[&format!("{scope}::{label}")].disposition,
            Disposition::Evaluated {
                outcome: Outcome::Conflict {
                    kind: ConflictKind::CertifiedEnclosure,
                    ..
                }
            }
        ));
    }
    let joint = &audit.findings[&format!("{scope}::global_joint")];
    assert_eq!(joint.observed.len(), 2);
    assert_eq!(
        joint.measures["joint.endpoints"],
        format!("{scope}::xenon_absorption")
    );
    assert!(!joint.measures.contains_key("joint.excluded"));
    assert!(audit.coverage.joint_excluded.is_empty());
}

#[test]
fn hydrogenic_scalar_scopes_audit_systematics_limited_and_rydberg_free_conflict() {
    let relative = "atomic/hydrogenic_scalar.plumb";
    let scope = "std.atomic.hydrogenic_scalar.transitions";
    let weak = audited(relative, "scalar_weak_muon_philic", scope);
    assert_eq!(
        weak.audit_summary.unwrap().status,
        AuditStatus::SystematicsLimited
    );
    assert_eq!(
        weak.findings[&format!("{scope}::global_joint")]
            .observed
            .len(),
        4
    );

    let scope = "std.atomic.hydrogenic_scalar.rydberg_free_transitions";
    let universal = audited(relative, "scalar_universal_candidate", scope);
    assert_eq!(
        universal.audit_summary.unwrap().status,
        AuditStatus::Contradicted
    );
    let joint = &universal.findings[&format!("{scope}::global_joint")];
    assert_eq!(joint.disposition.class_key(), "conflict");
    assert_eq!(joint.observed.len(), 3);
    assert_eq!(joint.measures["conflict_core"], "scalar_optical_contrast");
    let optical = &universal.findings[&format!("{scope}::optical")].observed[0];
    for tag in [
        "benchmark.parthey_2011_hydrogen_1s2s",
        "benchmark.maisenbacher_2026_2s6p",
    ] {
        assert!(optical.lineage.tags.contains(tag), "{optical:?}");
    }
    for line in ["york", "crema"] {
        let finding = &universal.findings[&format!("{scope}::{line}")];
        assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
    }
}
