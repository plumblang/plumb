use plumb::check::Report;
use plumb::domain::{AuditStatus, Disposition, Finding, Outcome, RefusalReason};
use plumb::evaluate::num::{q_canonical, q_int, unit_symbol_scale};
use plumb::runner::{AuditSelection, RunOptions, default_std_root, lock_dir, run_audit, run_check};
use std::fmt::Write as _;
use std::fs;

const COSMOLOGY_CORE: &str =
    "pantheon_plus_calibrator_mb,pantheon_plus_disjoint_sn,planck_pr4_camspec_compressed";

fn checked(source: &str) -> Report {
    let candidate = tempfile::NamedTempFile::with_suffix(".plumb").unwrap();
    fs::write(candidate.path(), source).unwrap();
    let report = run_check(
        candidate.path(),
        RunOptions {
            std_root: default_std_root().as_deref(),
            ..RunOptions::default()
        },
    )
    .unwrap()
    .report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    report
}

fn assert_core(finding: &Finding, core: &str) {
    assert_eq!(finding.disposition.class_key(), "conflict");
    assert_eq!(finding.measures["conflict_core"], core);
    assert_eq!(finding.measures["conflict_core.minimal"], "proved");
    assert_eq!(finding.measures["conflict_cores.complete"], "true");
    assert!(
        finding.measures["conflict_cores"]
            .as_str()
            .unwrap()
            .split("; ")
            .any(|entry| entry == core)
    );
}

#[test]
fn flat_lcdm_has_a_certified_minimal_core_in_both_cosmology_scopes() {
    let witness = tempfile::NamedTempFile::with_suffix(".json").unwrap();
    fs::write(
        witness.path(),
        r#"{"little_h":"0.68339","b":"0.022389","bc":"0.13983","M_B":"-19.408 mag","delay":"0.25 Gyr"}"#,
    )
    .unwrap();
    let witness_path = witness.path();
    std::thread::scope(|s| {
        let handles: Vec<_> = [
            ("std.cosmology", "flat_lcdm_growth", None),
            (
                "std.cosmology.expansion",
                "flat_lcdm_background",
                Some(witness_path),
            ),
        ]
        .into_iter()
        .map(|(scope, baseline, proposal)| {
            s.spawn(move || {
                let candidate = tempfile::NamedTempFile::with_suffix(".plumb").unwrap();
                fs::write(
                    candidate.path(),
                    format!("import {scope}\ntheory control extends {baseline} {{}}\n"),
                )
                .unwrap();
                let report = run_audit(
                    candidate.path(),
                    AuditSelection {
                        theory: Some("control"),
                        scope: Some(scope),
                        witness: proposal,
                    },
                    RunOptions::default(),
                )
                .unwrap()
                .report;
                assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
                assert_eq!(
                    report.audit_summary.unwrap().status,
                    AuditStatus::Contradicted
                );
                let joint = &report.findings[&format!("{scope}::global_joint")];
                assert_core(joint, COSMOLOGY_CORE);
                if scope == "std.cosmology.expansion" {
                    for name in [
                        "ladder",
                        "sn_shape",
                        "bao",
                        "early",
                        "deuterium",
                        "helium",
                        "clocks",
                        "age",
                        "global_joint",
                    ] {
                        assert!(
                            report.findings.contains_key(&format!("{scope}::{name}")),
                            "missing {scope}::{name}"
                        );
                    }
                    assert_eq!(
                        joint.measures["conditional.observed"],
                        "pantheon_plus_disjoint_sn"
                    );
                }
            })
        })
        .collect();
        for handle in handles {
            if let Err(payload) = handle.join() {
                std::panic::resume_unwind(payload);
            }
        }
    });
}

#[test]
fn dropping_any_cosmology_core_member_admits_a_shared_witness() {
    let report = checked(
        r#"
import std.cosmology.expansion

compare early_and_ladder: planck_pr4_camspec_compressed, pantheon_plus_calibrator_mb ~ flat_lcdm_background
  witness little_h = 0.6724786, b = 0.02223208, bc = 0.14207901, M_B = -19.252917112 mag
  accept planck_pr4_camspec_compressed.chi2 <= 9
  accept pantheon_plus_calibrator_mb.chi2 <= 9
  by consistency_graph

compare early_and_shape: planck_pr4_camspec_compressed, pantheon_plus_disjoint_sn ~ flat_lcdm_background
  witness little_h = 0.6724786, b = 0.02223208, bc = 0.14207901, M_B = -19.44253 mag
  accept planck_pr4_camspec_compressed.chi2 <= 9
  accept pantheon_plus_disjoint_sn.chi2 <= 40
  by consistency_graph

compare ladder_and_shape: pantheon_plus_calibrator_mb, pantheon_plus_disjoint_sn ~ flat_lcdm_background
  witness little_h = 0.72, bc = 0.149, M_B = -19.30421 mag
  accept pantheon_plus_calibrator_mb.chi2 <= 9
  accept pantheon_plus_disjoint_sn.chi2 <= 40
  by consistency_graph
"#,
    );
    for name in ["early_and_ladder", "early_and_shape", "ladder_and_shape"] {
        assert_eq!(
            report.findings[name].disposition.class_key(),
            "compared",
            "{name}"
        );
    }
}

const PROJECTION_FIXTURE: &str = r#"
role local: Dimensionless
role early: Dimensionless
role shape: Dimensionless
role fixed: Dimensionless
measurement ladder: local = 0 +- 0.1 {}
measurement cmb: early = 0 +- 0.1 {}
measurement diagram: shape = 1 +- 0.1 {}
theory reference {
  param x in [0, 2]
  param y in [-1, 1]
  predict local = x
  predict early = y
  predict shape = x^2
  predict fixed = 0
}
"#;

fn padded(mut source: String, count: usize) -> (String, Vec<String>) {
    let mut names = Vec::new();
    for i in 0..count {
        let name = format!("pad{i}");
        writeln!(source, "measurement {name}: fixed = 0 +- 1 {{}}").unwrap();
        names.push(name);
    }
    (source, names)
}

#[test]
fn strict_joint_zero_is_refused_and_inclusive_zero_passes() {
    let report = checked(
        r#"
role fixed: Dimensionless
measurement a: fixed = 0 +- 1 {}
measurement b: fixed = 0 +- 1 {}
theory model { predict fixed = 0 }
compare strict_zero: a, b ~ model accept chi2 < 0 by consistency_graph
compare inclusive_zero: a, b ~ model accept chi2 <= 0 by consistency_graph
"#,
    );
    let strict = &report.findings["strict_zero"];
    assert!(matches!(
        strict.disposition,
        Disposition::Blocked {
            reason: RefusalReason::IncompatibleConditioning,
            ..
        }
    ));
    assert!(
        !strict
            .measures
            .keys()
            .any(|k| k.starts_with("conflict_core"))
    );
    let inclusive = &report.findings["inclusive_zero"];
    assert_eq!(inclusive.disposition.class_key(), "compared");
    assert_eq!(inclusive.measures["chi2"], "0");
}

#[test]
fn correlated_root_exclusion_explicitly_leaves_the_core_uncertified() {
    let (mut source, padding) = padded(
        r#"
role fixed: Dimensionless
role distance: m
role anchor: m
measurement a: distance {
  value 2 pc
  noise gaussian(sigma = 1e16 m)
}
measurement b: anchor = -3e16 +- 1e16 m {}
theory model {
  predict fixed = 0
  predict distance = 1 pc
  predict anchor = 0 m
}
"#
        .to_owned(),
        63,
    );
    let cut = parsec_score_cut();
    // The 65-row correlated comparison uses validated covariance. The joint
    // cut excludes the root even though the marginal cut on a is at its bound.
    writeln!(
        source,
        "correlated calibration: a, b cov 5e31 m^2
compare agreement: a, b, {} ~ model
  accept a.chi2 <= {cut}
  accept chi2 <= 25
  by consistency_graph
compare marginal: a ~ model accept chi2 <= {cut} by consistency_graph",
        padding.join(", ")
    )
    .unwrap();
    let report = checked(&source);
    assert_eq!(
        report.findings["marginal"].disposition.class_key(),
        "unresolved"
    );
    let finding = &report.findings["agreement"];
    assert!(
        matches!(
            &finding.disposition,
            Disposition::Evaluated { outcome: Outcome::Conflict { witness, .. } }
                if witness.contains("throughout the parameter domain")
        ),
        "{finding:?}"
    );
    assert_eq!(finding.measures["conflict_core.minimal"], "unproved");
    assert_eq!(finding.measures["conflict_cores.complete"], "false");
}

const DISJOINT_PROJECTIONS: &str = r#"
role fixed: Dimensionless
role near: Dimensionless
role far: Dimensionless
measurement a: near = 0 +- 1 {}
measurement b: far = 6 +- 1 {}
correlated calibration: a, b cov 0.5
"#;

#[test]
fn disjoint_affine_budget_projections_certify_the_pair() {
    let (mut source, padding) = padded(DISJOINT_PROJECTIONS.to_owned(), 63);
    writeln!(
        source,
        "theory model {{
  param x in [-2, 8]
  predict near = x
  predict far = x
  predict fixed = 0
}}
compare agreement: a, b, {} ~ model
  accept a.chi2 <= 1
  accept b.chi2 <= 1
  by consistency_graph",
        padding.join(", ")
    )
    .unwrap();
    let report = checked(&source);
    let finding = &report.findings["agreement"];
    assert_core(finding, "a,b");
    assert!(
        matches!(
            &finding.disposition,
            Disposition::Evaluated { outcome: Outcome::Conflict { witness, .. } }
                if witness.contains("budget projections on x are disjoint")
        ),
        "{finding:?}"
    );
}

#[test]
fn core_enumeration_distinguishes_two_conflicts_from_a_straddling_second_pair() {
    let (mut source, padding) = padded(DISJOINT_PROJECTIONS.to_owned(), 61);
    let cut = parsec_score_cut();
    writeln!(
        source,
        "role distance: m
measurement c: distance = 0 +- 1e16 m {{}}
measurement d: distance {{
  value 8e16 m
  noise gaussian(sigma = 1e16 m)
}}
theory model {{
  param x in [-2, 8]
  param y in [0, 8]
  predict near = x
  predict far = x
  predict distance = y * 1e16 m
  predict fixed = 0
}}
compare agreement: a, b, c, d, {} ~ model
  accept a.chi2 <= 1
  accept b.chi2 <= 1
  accept c.chi2 <= {cut}
  accept d.chi2 <= {cut}
  by consistency_graph",
        padding.join(", ")
    )
    .unwrap();
    let report = checked(&source);
    let finding = &report.findings["agreement"];
    assert_core(finding, "a,b");
    assert_eq!(finding.measures["conflict_cores"], "a,b; c,d");

    // The combined projection of c and d straddles the boundary at one parsec.
    let report = checked(&source.replace("value 8e16 m", "value 2 pc"));
    let finding = &report.findings["agreement"];
    assert_eq!(finding.disposition.class_key(), "conflict");
    assert_eq!(finding.measures["conflict_cores"], "a,b");
    assert_eq!(finding.measures["conflict_core.minimal"], "proved");
    assert_eq!(finding.measures["conflict_cores.complete"], "false");
}

#[test]
fn ellipsoid_seed_drops_an_irrelevant_affine_constraint() {
    let (mut source, padding) = padded(PROJECTION_FIXTURE.to_owned(), 64);
    writeln!(
        source,
        "correlated calibration: ladder, cmb cov 0.001
compare agreement: ladder, cmb, diagram, {} ~ reference
  accept ladder.chi2 <= 1
  accept cmb.chi2 <= 1
  accept diagram.chi2 <= 1
  by consistency_graph",
        padding.join(", ")
    )
    .unwrap();
    let report = checked(&source);
    let finding = &report.findings["agreement"];
    // The diagram band x^2 in [0.9, 1.1] misses the ladder window |x| <= 0.1.
    assert!(
        matches!(
            &finding.disposition,
            Disposition::Evaluated { outcome: Outcome::Conflict { witness, .. } }
                if witness.contains("budget projections on x are disjoint")
        ),
        "{finding:?}"
    );
    assert_core(finding, "diagram,ladder");
}

#[test]
fn a_local_only_screening_parameter_is_certified_as_accommodation() {
    let directory = tempfile::tempdir().unwrap();
    let std = directory.path().join("std");
    fs::create_dir(&std).unwrap();
    let (mut library, padding) = padded(PROJECTION_FIXTURE.to_owned(), 16);
    library.push_str(
        "scope frozen {
  baseline reference
  check local: ladder accept chi2 <= 1
  check early: cmb accept chi2 <= 1
  check late: diagram accept chi2 <= 1
",
    );
    for name in padding {
        writeln!(library, "  check control_{name}: {name} accept chi2 <= 1").unwrap();
    }
    library.push_str("}\n");
    fs::write(std.join("referee.plumb"), library).unwrap();
    lock_dir(&std).unwrap();
    let candidate = directory.path().join("candidate.plumb");
    fs::write(
        &candidate,
        r#"
theory screened extends reference {
  param enhancement in [0, 0.35]
  override predict local = x - 11.25 * log10(1 + enhancement)
}
"#,
    )
    .unwrap();
    let witness = directory.path().join("witness.json");
    fs::write(&witness, r#"{"x": "1", "y": "0", "enhancement": "0.227"}"#).unwrap();
    let report = run_audit(
        &candidate,
        AuditSelection {
            theory: Some("screened"),
            scope: Some("frozen"),
            witness: Some(&witness),
        },
        RunOptions {
            std_root: Some(&std),
            ..RunOptions::default()
        },
    )
    .unwrap()
    .report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    let summary = report.audit_summary.unwrap();
    assert_eq!(summary.status, AuditStatus::Accommodation, "{summary:?}");
    let evidence = summary.accommodation.unwrap();
    assert_eq!(evidence.parameters, ["enhancement"]);
    assert_eq!(evidence.conflict_core, ["diagram", "ladder"]);
}

#[test]
fn a_straddling_omission_never_certifies_minimality_or_completeness() {
    let cut = parsec_score_cut();
    let report = checked(&format!(
        r#"
role fixed: Dimensionless
role distance: m
measurement anchor: fixed = 1 +- 1 {{}}
measurement edge: distance {{
  value 2 pc
  noise gaussian(sigma = 1e16 m)
}}
theory model {{
  predict distance = 1 pc
  predict fixed = 0
}}
compare agreement: anchor, edge ~ model
  accept chi2 <= {cut}
  by consistency_graph
compare undecided: edge ~ model
  accept chi2 <= {cut}
  by consistency_graph
"#,
    ));
    let finding = &report.findings["agreement"];
    assert_eq!(finding.disposition.class_key(), "conflict");
    assert_eq!(finding.measures["conflict_core"], "anchor,edge");
    assert_eq!(finding.measures["conflict_core.minimal"], "unproved");
    assert_eq!(finding.measures["conflict_cores"], "");
    assert_eq!(finding.measures["conflict_cores.complete"], "false");
    assert_eq!(
        report.findings["undecided"].disposition.class_key(),
        "unresolved"
    );
}

fn parsec_score_cut() -> String {
    let parsec = unit_symbol_scale(&plumb::syntax::resolve::resolve_modules(&[]).0.units, "pc")
        .unwrap()
        .interval()
        .unwrap();
    let sigma = q_int(10_000_000_000_000_000);
    q_canonical(
        &((&parsec.lo * &parsec.lo + &parsec.hi * &parsec.hi) / (q_int(2) * &sigma * &sigma)),
    )
}
