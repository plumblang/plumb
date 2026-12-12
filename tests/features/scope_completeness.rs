use plumb::check::{
    MemoryStore, Report, audit_with_modules, check_with_modules, parity_point_with_modules,
};
use plumb::domain::{
    AdmissionStatus, AuditStatus, EmpiricalResult, ExecutionState, LimitMetric, RefusalReason,
    StudyLimit,
};
use plumb::evaluate::num::{Q, q_canonical, q_from_str, q_int};
use plumb::evidence::{ReceiptMetadata, build_receipt};
use plumb::syntax::diag::Code;
use plumb::syntax::parser::{dump, format, parse};
use plumb::syntax::span::{FileId, SourceFile};
use std::collections::BTreeMap;

const THEORY: &str = "theory proposal { param x in [0, 8] predict r = x }";

fn run(library: &str, theory: &str) -> Report {
    audit(library, theory, "proposal")
}

fn audit(library: &str, theory: &str, name: &str) -> Report {
    audit_scope(library, theory, name, "frozen")
}

fn audit_scope(library: &str, theory: &str, name: &str, scope: &str) -> Report {
    audit_with_modules(
        &[SourceFile::new("proposal.plumb", theory)],
        &BTreeMap::from([(
            "referee".into(),
            SourceFile::with_id(FileId(1), "referee.plumb", library),
        )]),
        &MemoryStore::default(),
        name,
        scope,
        None,
    )
}

fn status(report: &Report) -> AuditStatus {
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    report.audit_summary.as_ref().unwrap().status
}

fn number(report: &Report, block: &str, key: &str) -> Q {
    report.findings[block].measures[key].as_rational().unwrap()
}

fn bounds(report: &Report, block: &str, key: &str) -> plumb::evaluate::num::Interval {
    let (lo, hi) = report.findings[block].measures[key]
        .as_interval()
        .unwrap()
        .rationals()
        .unwrap();
    plumb::evaluate::num::Interval::new(lo, hi)
}

fn markdown(report: &Report) -> String {
    let receipt = build_receipt(
        ReceiptMetadata {
            workspace_lock_sha256: None,
            audit: None,
            predecessor_attempt_id: None,
            target: "proposal.plumb".into(),
            std_lock_sha256: String::new(),
            inputs_sha256: String::new(),
            execution: ExecutionState::Completed,
        },
        report.to_audit_body(None),
    )
    .unwrap();
    let bytes = serde_json::to_vec(&receipt).unwrap();
    let parsed: plumb::domain::Receipt = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(receipt.body, parsed.body);
    plumb::report::render_markdown(&parsed)
}

#[test]
fn alpha_encloses_one_and_five_degree_cutoffs() {
    for (dof, pass, fail, lo, hi) in [
        (1, "1.95", "1.97", "3.84", "3.85"),
        (5, "1.48", "1.49", "11.07", "11.08"),
    ] {
        let mut library = "role r\n".to_owned();
        let names: Vec<_> = (0..dof).map(|i| format!("obs{i}")).collect();
        for name in &names {
            library.push_str(&format!("measurement {name}: r = 0 +- 1\n"));
        }
        library.push_str(&format!(
            "scope frozen {{ check probe: {} accept chi2 <= alpha\n alpha 0.05 }}",
            names.join(", ")
        ));
        for (value, verdict) in [
            (pass, AuditStatus::Consistent),
            (fail, AuditStatus::Contradicted),
        ] {
            let report = run(
                &library,
                &format!("theory proposal {{ predict r = {value} }}"),
            );
            assert_eq!(status(&report), verdict, "{:?}", report.findings);
            let finding = &report.findings["frozen::probe"];
            assert_eq!(finding.measures["chi2.dof"], dof.to_string());
            assert!(bounds(&report, "frozen::probe", "chi2.cutoff").lo > q_from_str(lo).unwrap());
            assert!(bounds(&report, "frozen::probe", "chi2.cutoff").hi < q_from_str(hi).unwrap());
        }
    }
}

#[test]
fn calibrated_cut_requires_a_valid_scope_alpha_and_fixed_cuts_still_work() {
    for policy in ["", "alpha 0", "alpha 1", "alpha 1.1", "alpha -0.1"] {
        let library = format!(
            "role r\nmeasurement a: r = 0 +- 1\nscope frozen {{ {policy}\n check probe: a accept chi2 <= alpha }}"
        );
        let report = run(&library, "theory proposal { predict r = 2 }");
        assert!(report.findings.is_empty(), "{:?}", report.findings);
        assert!(!report.diagnostics.is_empty(), "{policy}");
    }
    let library = "role r\nmeasurement a: r = 0 +- 1\nscope frozen { alpha 0.05\n check probe: a accept chi2 <= 4 }";
    let report = run(library, "theory proposal { predict r = 2 }");
    assert_eq!(status(&report), AuditStatus::Consistent);
    assert!(
        !report.findings["frozen::probe"]
            .measures
            .contains_key("chi2.alpha")
    );
}

#[test]
fn notes_hash_and_render_without_adding_an_obligation() {
    let library =
        "role r\nmeasurement a: r = 1 +- 1\nscope frozen { check probe: a accept chi2 <= 1 }";
    let notes = r#"note "Measured in the lab."
    note sample.caveat "The sample is restricted.""#;
    let annotated = library.replace("scope frozen {", &format!("scope frozen {{ {notes}\n"));
    let report = run(&annotated, THEORY);
    let plain = run(library, THEORY);
    assert_eq!(status(&report), AuditStatus::Consistent);
    assert_eq!(report.coverage, plain.coverage);
    assert_ne!(report.ir_sha256, plain.ir_sha256);
    let notes = &report.scope_notes["frozen"];
    assert_eq!(notes.len(), 2);
    assert_eq!(notes[0].name, None);
    assert_eq!(notes[1].name.as_deref(), Some("sample.caveat"));
    assert!(markdown(&report).contains("The sample is restricted."));

    let open = run(
        &annotated.replace("note sample.caveat", "open sample.caveat"),
        THEORY,
    );
    assert_eq!(status(&open), AuditStatus::Incomplete);
    assert_eq!(open.coverage.incomplete, Some(1));
    assert_eq!(
        open.findings["sample.caveat"].disposition.class_key(),
        "unassessed"
    );
}

fn tension(observation: &str, threshold: &str) -> Report {
    run(
        &format!(
            r#"
role r
measurement a: r = 0 +- 1
measurement b: r = {observation} +- 1
scope frozen {{
    check left: a accept chi2 <= 100
    check right: b accept chi2 <= 100
    accept q_dmap <= {threshold}
}}
"#
        ),
        THEORY,
    )
}

#[test]
fn q_dmap_gates_an_otherwise_compared_audit() {
    let pass = tension("4", "8");
    assert_eq!(
        status(&pass),
        AuditStatus::Consistent,
        "{:?}",
        pass.findings
    );
    assert_eq!(bounds(&pass, "frozen::q_dmap", "q_dmap").hi, q_int(8));
    assert!(markdown(&pass).contains("q_dmap ≤ 8 — passed"));
    let looser = tension("4", "9");
    assert_eq!(status(&looser), AuditStatus::Consistent);
    assert_eq!(
        pass.findings["frozen::global_joint"].comparison_inputs,
        looser.findings["frozen::global_joint"].comparison_inputs
    );
    assert_ne!(
        pass.findings["frozen::q_dmap"].comparison_inputs,
        looser.findings["frozen::q_dmap"].comparison_inputs
    );
    let conflict = tension("4", "7");
    assert_eq!(status(&conflict), AuditStatus::Contradicted);
    for block in ["left", "right", "global_joint"] {
        assert_eq!(
            conflict.findings[&format!("frozen::{block}")]
                .disposition
                .class_key(),
            "compared"
        );
    }
    assert_eq!(
        conflict.findings["frozen::q_dmap"].disposition.class_key(),
        "conflict"
    );

    let initial = tension("exp(1)", "9");
    assert_eq!(status(&initial), AuditStatus::Consistent);
    let plumb::evaluate::num::Interval { lo, hi } = bounds(&initial, "frozen::q_dmap", "q_dmap");
    assert!(lo < hi, "{:?}", initial.findings);
    let mid = q_canonical(&((lo + hi) / q_int(2)));
    let straddle = tension("exp(1)", &mid);
    assert_eq!(status(&straddle), AuditStatus::Unresolved);
    assert_eq!(
        straddle.findings["frozen::q_dmap"].disposition.class_key(),
        "unresolved"
    );

    let refused = tension("4", "-1");
    assert!(refused.findings.is_empty());
    assert!(refused.diagnostics[0].message.contains("nonnegative"));
}

#[test]
fn q_dmap_uses_the_likelihood_partition_even_when_an_unrelated_proof_is_open() {
    let data = r#"
role r
role s
measurement a: r = 0 +- 1
measurement b: r = 6 +- 1
measurement c: s = 0 +- 1
claim identity: exp(1) > 2 by exact_rational
scope frozen {
    check left: a accept chi2 <= 100
    check right: b accept chi2 <= 100
    accept q_dmap <= 10
    check identity
}
"#;
    for (gap, gap_status) in [
        ("check identity", AuditStatus::Unresolved),
        ("open unseen \"No data\"", AuditStatus::Incomplete),
    ] {
        let scope = data.replace("check identity", gap);
        let conflict = run(&scope, THEORY);
        assert_eq!(status(&conflict), AuditStatus::Contradicted);
        assert_eq!(bounds(&conflict, "frozen::q_dmap", "q_dmap").lo, q_int(18));
        let summary = conflict.audit_summary.as_ref().unwrap();
        assert_eq!(summary.empirical, plumb::domain::EmpiricalResult::Conflict);
        assert!(summary.secondary_statuses.contains(&gap_status));
        let ok = run(&scope.replace("<= 10\n", "<= 18\n"), THEORY);
        assert_eq!(status(&ok), gap_status);
        assert_eq!(
            ok.findings["frozen::q_dmap"].measures["q_dmap.result"],
            "passed"
        );
    }
    for gap in [
        "check third: c accept chi2 <= 100",
        "check third: c accept chi2 <= 100 after identity",
    ] {
        let scope = data.replace("check identity", &format!("check identity\n    {gap}"));
        let missing = run(&scope, THEORY);
        assert_eq!(status(&missing), AuditStatus::Incomplete);
        let gate = &missing.findings["frozen::q_dmap"];
        assert_eq!(gate.disposition.class_key(), "unresolved");
        assert!(!gate.measures.contains_key("q_dmap"));
    }
}

const NAMED_CONTROL: &str = r#"
assumption stat.control: statistical
measurement c: r {
    value 0
    bounded offset: abs(delta) <= 2 along 1
    noise gaussian(sigma = 1) assuming stat.control
}
theory control { predict r = 0 }
compare control_check: c ~ control accept chi2 <= 4 by bounded_gaussian
"#;

#[test]
fn named_comparison_keeps_a_certified_q_dmap_conflict() {
    let library = format!(
        r#"
role r
measurement a: r = 1 +- 1
measurement b: r = 2 +- 1
{NAMED_CONTROL}
scope frozen {{
    check left: a accept chi2 <= 1
    check right: b accept chi2 <= 1
    check control_check
    accept q_dmap <= 0
}}
"#,
    );
    for (prediction, outcome) in [
        ("0", "compared"),
        ("3", "systematics_limited"),
        ("5", "conflict"),
    ] {
        let library = library.replace("predict r = 0", &format!("predict r = {prediction}"));
        let report = run(&library, THEORY);
        assert_eq!(status(&report), AuditStatus::Contradicted);
        let control = &report.findings["control_check"];
        assert_eq!(control.disposition.class_key(), outcome);
        let tension = &report.findings["frozen::q_dmap"];
        assert_eq!(tension.disposition.class_key(), "conflict");
        assert_eq!(
            report.audit_summary.as_ref().unwrap().empirical,
            EmpiricalResult::Conflict
        );
        for id in ["frozen::global_joint", "frozen::q_dmap"] {
            assert_eq!(
                report.findings[id].assumptions.contains("stat.control"),
                outcome != "conflict"
            );
        }
        assert_eq!(
            bounds(&report, "frozen::q_dmap", "q_dmap"),
            plumb::evaluate::num::Interval::point(q_from_str("1/2").unwrap())
        );
    }
}

#[test]
fn q_dmap_distinguishes_an_independent_gap_from_an_incomplete_likelihood() {
    let study = r#"
role r
role s
role t
measurement a: r = 0 +- 1
measurement b: s = 6 +- 1
measurement c: t = 0 +- 1
theory control { predict r = 5 }
compare extra: c ~ control accept chi2 <= 1 by consistency_graph
assumption stat.published: statistical
inference endpt: t { noise published_interval(lower = 1, upper = 3, level = 0.9) assuming stat.published }
scope frozen {
  check left: a accept chi2 <= 100
  check right: b accept chi2 <= 100
  accept q_dmap <= 10
  GAP
}
"#;
    let model = "theory proposal { param x in [-10,10] param z in [0,4] predict r = x predict s = x predict t = z }";
    for gap in ["check endpoint: endpt by exclusion_contour", "check extra"] {
        for (aux, local) in [
            (String::new(), gap.to_owned()),
            (
                format!("scope aux {{ {gap} }}"),
                "share witness with aux".to_owned(),
            ),
        ] {
            let library = format!("{}\n{aux}", study.replace("GAP", &local));
            let result = run(&library, model);
            assert_eq!(status(&result), AuditStatus::Contradicted);
            assert_eq!(bounds(&result, "frozen::q_dmap", "q_dmap").lo, q_int(18));
            let summary = result.audit_summary.as_ref().unwrap();
            assert_eq!(summary.empirical, EmpiricalResult::Conflict);
            assert!(summary.tested_domain.witness_obligation.is_none());
            let pass = run(&library.replace("q_dmap <= 10", "q_dmap <= 18"), model);
            assert_ne!(
                pass.audit_summary.unwrap().empirical,
                EmpiricalResult::Agreement
            );
        }
    }
    let contour = study.replace("GAP", "check endpoint: endpt by exclusion_contour");
    for prediction in ["predict t = x", "predict t = 1/x", ""] {
        let candidate = model.replace("predict t = z", prediction);
        let report = run(&contour, &candidate);
        assert_eq!(status(&report), AuditStatus::Contradicted);
        assert_eq!(bounds(&report, "frozen::q_dmap", "q_dmap").lo, q_int(18));
        assert_eq!(bounds(&report, "frozen::q_dmap", "q_dmap").hi, q_int(18));
        let open = run(&contour.replace("q_dmap <= 10", "q_dmap <= 18"), &candidate);
        assert_eq!(
            open.findings["frozen::q_dmap"].measures["q_dmap.result"],
            "passed"
        );
        let summary = open.audit_summary.unwrap();
        assert_eq!(summary.empirical, EmpiricalResult::Undetermined);
        assert!(summary.tested_domain.witness_obligation.is_none());
    }
    let report = run(
        &study.replace("GAP", "check missing: c accept chi2 <= 100"),
        &model.replace("predict t = z", ""),
    );
    let q = &report.findings["frozen::q_dmap"];
    assert_eq!(q.disposition.class_key(), "unresolved");
    assert!(!q.measures.contains_key("q_dmap"));
}

#[test]
fn named_contours_covering_the_entire_domain_allow_the_joint_witness() {
    let study = r#"
role r
role t
measurement a: r = 0 +- 1
assumption stat.published: statistical
inference endpt: t { noise published_interval(lower = 1, upper = 3, level = 0.9) assuming stat.published }
theory model { param x in [-10,10] predict r = x predict t = x / 20 + 2 }
compare epi: endpt ~ model by exclusion_contour
scope frozen {
  check left: a accept chi2 <= 1
  check EP
}
"#;
    for endpoint in ["endpoint: endpt by exclusion_contour", "epi"] {
        let result = audit(&study.replace("EP", endpoint), "", "model");
        let summary = result.audit_summary.unwrap();
        assert_eq!(summary.empirical, EmpiricalResult::Agreement);
        assert!(summary.tested_domain.whole_box.contains_key("x"));
        assert_eq!(
            summary.tested_domain.witness_obligation.as_deref(),
            Some("frozen::left")
        );
    }
}

#[test]
fn baseline_q_dmap_conflict_counts_for_predictive_surplus() {
    let library = r#"
role r
role s
measurement a: r = 0 +- 1
measurement b: s = 4 +- 1
theory reference { param x in [0, 8] predict r = x predict s = x }
scope frozen {
    baseline reference
    check left: a accept chi2 <= 100
    check right: b accept chi2 <= 100
    accept q_dmap <= 7
}
"#;
    let baseline = audit(library, "", "reference");
    assert_eq!(status(&baseline), AuditStatus::Contradicted);
    assert_eq!(
        baseline.findings["frozen::global_joint"]
            .disposition
            .class_key(),
        "compared"
    );
    assert_eq!(bounds(&baseline, "frozen::q_dmap", "q_dmap").lo, q_int(8));

    let proposal = "theory proposal extends reference { param y in [0, 8] override predict s = y }";
    let candidate = run(library, proposal);
    assert_eq!(bounds(&candidate, "frozen::q_dmap", "q_dmap").hi, q_int(0));
    assert_eq!(status(&candidate), AuditStatus::Accommodation);
    let accommodation = candidate.audit_summary.unwrap().accommodation.unwrap();
    assert_eq!(accommodation.parameters, ["y"]);
    assert_eq!(accommodation.conflict_core, ["a", "b"]);

    let library = library
        .replace("role s", "role s\nrole control")
        .replace(
            "theory reference",
            "measurement c: control = 0 +- 1\ntheory reference",
        )
        .replace("predict s = x", "predict s = x predict control = 0")
        .replace(
            "accept q_dmap",
            "check control_block: c accept chi2 <= 100\n    accept q_dmap",
        );
    let baseline = audit(&library, "", "reference");
    assert_eq!(bounds(&baseline, "frozen::q_dmap", "q_dmap").lo, q_int(8));
    let shared_parameter = "theory proposal extends reference {
        param y in [0, 8] override predict s = y override predict control = y - 4
    }";
    let report = run(&library, shared_parameter);
    assert_eq!(status(&report), AuditStatus::Consistent);
    assert!(report.audit_summary.unwrap().accommodation.is_none());

    let separate_parameters = "theory proposal extends reference {
        param y in [0, 8] param w in [-1, 1] override predict s = y override predict control = w
    }";
    let report = run(&library, separate_parameters);
    assert_eq!(status(&report), AuditStatus::Accommodation);
    let accommodation = report.audit_summary.unwrap().accommodation.unwrap();
    assert_eq!(accommodation.parameters, ["y"]);
    assert_eq!(accommodation.conflict_core, ["a", "b"]);

    let multi_observation = library
        .replace("check right: b", "check right: b, c")
        .replace("    check control_block: c accept chi2 <= 100\n", "");
    let baseline = audit(&multi_observation, "", "reference");
    assert_eq!(bounds(&baseline, "frozen::q_dmap", "q_dmap").lo, q_int(8));
    let report = run(&multi_observation, separate_parameters);
    assert_eq!(status(&report), AuditStatus::Unresolved);
    assert!(report.audit_summary.unwrap().accommodation.is_none());
}

const THREE_BLOCK_TENSION: &str = r#"
role r
role s
role t
measurement a: r = 0 +- 1
measurement b: s = 4 +- 1
measurement c: t = 4 +- 1
theory reference { param x in [0, 8] predict r = x predict s = x predict t = x }
scope frozen {
    baseline reference
    check first: a accept chi2 <= 100
    check second: b accept chi2 <= 100
    check third: c accept chi2 <= 100
    accept q_dmap <= 7
}
"#;

#[test]
fn baseline_q_dmap_cores_survive_a_joint_budget_conflict() {
    let library = THREE_BLOCK_TENSION
        .replace("first: a accept chi2 <= 100", "first: a accept chi2 <= 1")
        .replace("second: b accept chi2 <= 100", "second: b accept chi2 <= 1");
    let baseline = audit(&library, "", "reference");
    let joint = &baseline.findings["frozen::global_joint"];
    assert_eq!(joint.disposition.class_key(), "conflict");
    assert_eq!(joint.measures["conflict_core"], "a,b");

    let candidate = run(
        &library,
        "theory proposal extends reference { param y in [0, 8] override predict s = x + 4 override predict t = y }",
    );
    assert_eq!(status(&candidate), AuditStatus::Accommodation);
    let accommodation = candidate.audit_summary.unwrap().accommodation.unwrap();
    assert_eq!(accommodation.parameters, ["y"]);
    assert_eq!(accommodation.conflict_core, ["a", "b", "c"]);
}

#[test]
fn baseline_q_dmap_cores_survive_an_incomplete_partition() {
    let library = r#"
role endpoint
role control
role r
role s
assumption stat.published: statistical
inference contour: endpoint {
    noise published_interval(lower = 1, upper = 3, level = 0.9) assuming stat.published
}
measurement b: control = 0 +- 1
measurement c: r = 0 +- 1
measurement d: s = 4 +- 1
theory reference { param x in [0, 8] predict endpoint = 0 predict control = 0 predict r = x predict s = x }
scope frozen {
    baseline reference
    check first: contour by exclusion_contour
    check second: b accept chi2 <= 100 after first
    check third: c accept chi2 <= 100
    check fourth: d accept chi2 <= 100
    accept q_dmap <= 7
}
"#;
    let baseline = audit(library, "", "reference");
    assert_eq!(status(&baseline), AuditStatus::Contradicted);
    assert_eq!(
        baseline.findings["frozen::first"].disposition.class_key(),
        "conflict"
    );
    assert!(matches!(
        &baseline.findings["frozen::second"].disposition,
        plumb::domain::Disposition::Blocked {
            reason: RefusalReason::BlockedByUpstream,
            blocked_by: Some(id),
            ..
        } if id == "frozen::first"
    ));
    assert_eq!(
        bounds(&baseline, "frozen::global_joint", "q_dmap").lo,
        q_int(8)
    );

    let proposal = "theory proposal extends reference {
        param y in [0, 8] override predict endpoint = 2 override predict s = y
    }";
    let candidate = run(library, proposal);
    assert_eq!(status(&candidate), AuditStatus::Accommodation);
    let accommodation = candidate.audit_summary.unwrap().accommodation.unwrap();
    assert_eq!(accommodation.parameters, ["y"]);
    assert_eq!(accommodation.conflict_core, ["c", "contour", "d"]);

    let with_control = library
        .replace(
            "measurement b: control = 0 +- 1",
            "measurement b: control = 0 +- 1\nmeasurement e: control = 0 +- 1",
        )
        .replace(
            "accept q_dmap",
            "check fifth: e accept chi2 <= 100\n    accept q_dmap",
        );
    let with_control_reader = proposal.replace(
        "predict s = y",
        "predict s = y override predict control = y - 4",
    );
    let candidate = run(&with_control, &with_control_reader);
    assert_eq!(
        candidate.findings["frozen::q_dmap"].disposition.class_key(),
        "compared"
    );
    assert_eq!(status(&candidate), AuditStatus::Unresolved);
}

#[test]
fn incomplete_baseline_refit_is_unresolved_with_or_without_q_dmap() {
    let library = r#"
role endpoint
role control
role r
assumption stat.published: statistical
inference contour: endpoint {
    noise published_interval(lower = 1, upper = 3, level = 0.9) assuming stat.published
}
measurement b: control = 0 +- 1
measurement c: r = 4 +- 1
theory reference { param x in [0, 8] predict endpoint = 0 predict control = x predict r = x }
scope frozen {
    baseline reference
    check first: contour by exclusion_contour
    check second: b accept chi2 <= 1 after first
    check third: c accept chi2 <= 1
    Q_DMAP
}
"#;
    let proposal = "theory proposal extends reference {
        param y in [0, 8] override predict endpoint = 2 override predict r = y
    }";
    for policy in ["", "accept q_dmap <= 100"] {
        let library = library.replace("Q_DMAP", policy);
        let baseline = audit(&library, "", "reference");
        assert_eq!(status(&baseline), AuditStatus::Contradicted);
        assert_eq!(
            baseline.findings["frozen::first"].disposition.class_key(),
            "conflict"
        );
        assert!(matches!(
            &baseline.findings["frozen::second"].disposition,
            plumb::domain::Disposition::Blocked {
                reason: RefusalReason::BlockedByUpstream,
                blocked_by: Some(id),
                ..
            } if id == "frozen::first"
        ));
        let candidate = run(&library, proposal);
        assert_eq!(
            candidate.findings["frozen::global_joint"]
                .disposition
                .class_key(),
            "compared"
        );
        if !policy.is_empty() {
            assert_eq!(
                candidate.findings["frozen::q_dmap"].disposition.class_key(),
                "compared"
            );
        }
        assert_eq!(status(&candidate), AuditStatus::Unresolved, "{policy}");
        assert!(candidate.audit_summary.unwrap().accommodation.is_none());
    }
}

#[test]
fn overlapping_baseline_q_dmap_cores_are_independent_of_block_order() {
    let reordered = THREE_BLOCK_TENSION.replace(
        "check second: b accept chi2 <= 100\n    check third: c accept chi2 <= 100",
        "check third: c accept chi2 <= 100\n    check second: b accept chi2 <= 100",
    );
    let three_block_core = THREE_BLOCK_TENSION.replace("q_dmap <= 7", "q_dmap <= 9");
    let proposal = "theory proposal extends reference { param y in [0, 8] override predict s = y override predict t = y }";
    for library in [THREE_BLOCK_TENSION, &reordered, &three_block_core] {
        let report = run(library, proposal);
        assert_eq!(status(&report), AuditStatus::Accommodation);
        let accommodation = report.audit_summary.unwrap().accommodation.unwrap();
        assert_eq!(accommodation.parameters, ["y"]);
        assert_eq!(accommodation.conflict_core, ["a", "b", "c"]);
    }
}

#[test]
fn inconclusive_baseline_q_dmap_subset_cannot_certify_predictive_surplus() {
    let pair = tension("exp(1)", "9");
    let plumb::evaluate::num::Interval { lo, hi } = bounds(&pair, "frozen::q_dmap", "q_dmap");
    assert!(lo < hi);
    let threshold = q_canonical(&((lo + hi) / q_int(2)));
    let library = THREE_BLOCK_TENSION
        .replace("b: s = 4", "b: s = exp(1)")
        .replace("q_dmap <= 7", &format!("q_dmap <= {threshold}"));
    let baseline = audit(&library, "", "reference");
    assert_eq!(
        baseline.findings["frozen::q_dmap"].disposition.class_key(),
        "conflict"
    );

    let report = run(
        &library,
        "theory proposal extends reference { param y in [0, 8] override predict s = y override predict t = 4 }",
    );
    assert_eq!(
        report.findings["frozen::q_dmap"].disposition.class_key(),
        "compared"
    );
    assert_eq!(status(&report), AuditStatus::Unresolved);
    assert!(report.audit_summary.unwrap().accommodation.is_none());
}

const SCOPES: &str = r#"
role r
measurement a: r = 1 +- 1
measurement b: r = 5 +- 1
scope frozen {
    share witness with companion
    check left: a accept chi2 <= 1
}
scope companion {
    check right: b accept chi2 <= 1
}
"#;

#[test]
fn linked_scopes_need_one_witness_and_refuse_unknown_or_cyclic_links() {
    let pass = run(&SCOPES.replace("= 5", "= 2"), THEORY);
    assert_eq!(status(&pass), AuditStatus::Consistent);
    let x = number(&pass, "frozen::shared_witness", "witness.x");
    assert!((q_int(1)..=q_int(2)).contains(&x));
    let fail = run(SCOPES, THEORY);
    assert_eq!(status(&fail), AuditStatus::Contradicted);
    for block in ["frozen::left", "companion::right"] {
        assert_eq!(fail.findings[block].disposition.class_key(), "compared");
    }
    assert_eq!(
        fail.findings["frozen::shared_witness"]
            .disposition
            .class_key(),
        "conflict"
    );
    for (library, code) in [
        (
            SCOPES.replace("with companion", "with missing"),
            Code::UnresolvedName,
        ),
        (
            SCOPES.replace(
                "scope companion {",
                "scope companion { share witness with frozen",
            ),
            Code::DependencyCycle,
        ),
    ] {
        let report = run(&library, THEORY);
        assert!(report.findings.is_empty());
        assert!(
            report.diagnostics.iter().any(|d| d.code == code),
            "{:?}",
            report.diagnostics
        );
    }
}

#[test]
fn named_controls_gate_the_scope_without_testing_the_candidate() {
    let library = r#"
role r
role s
measurement a: r = 0 +- 1
measurement b: s = 6 +- 1
theory control { predict r = 0 }
compare reference_check: a ~ control accept chi2 <= 1 by consistency_graph
scope frozen { check reference_check }
"#;
    let proposal = "theory proposal extends control { override predict r = 10 predict s = 6 }";
    for (prediction, result, verdict) in [
        ("0", "compared", AuditStatus::Unresolved),
        ("10", "conflict", AuditStatus::Contradicted),
    ] {
        let library = library.replace("predict r = 0", &format!("predict r = {prediction}"));
        let report = run(&library, proposal);
        assert_eq!(status(&report), verdict);
        let summary = report.audit_summary.unwrap();
        assert_eq!(summary.empirical, EmpiricalResult::Undetermined);
        assert!(summary.tested_domain.witness_obligation.is_none());
        assert_eq!(
            report.findings["reference_check"].disposition.class_key(),
            result
        );
        assert_eq!(
            summary.conflicts.contains(&"reference_check".to_owned()),
            result == "conflict"
        );

        let mixed = library.replace(
            "check reference_check",
            "check reference_check check trial: b accept chi2 <= 1",
        );
        let pass = run(&mixed, proposal);
        assert_eq!(
            pass.audit_summary.unwrap().empirical,
            if prediction == "0" {
                EmpiricalResult::Agreement
            } else {
                EmpiricalResult::Undetermined
            }
        );
        let miss = run(&mixed, &proposal.replace("predict s = 6", "predict s = 0"));
        assert_eq!(
            miss.audit_summary.unwrap().empirical,
            EmpiricalResult::Conflict
        );
    }
}

#[test]
fn named_checks_must_coordinate_parameters_connected_by_domain_constraints() {
    let library = r#"
role r
role s
measurement a: r = 0 +- 1
measurement b: s = 6 +- 1
theory proposal { param x in [-10,10] param y in [-10,10] predict r = x predict s = y }
compare first: a ~ proposal accept chi2 <= 1 by consistency_graph
compare second: b ~ proposal accept chi2 <= 1 by consistency_graph
scope frozen { check first check second }
"#;
    for entries in [
        "check first check second",
        "check first check right: b accept chi2 <= 1",
        "share witness with companion check first }\nscope companion { check second",
    ] {
        let library = library.replace("check first check second", entries);
        let separate = run(&library, "");
        assert_eq!(status(&separate), AuditStatus::Consistent);
        let joint = if entries.contains("share witness") {
            "frozen::shared_witness"
        } else {
            "frozen::global_joint"
        };
        assert_eq!(number(&separate, joint, "witness.x"), q_int(0));
        assert_eq!(number(&separate, joint, "witness.y"), q_int(6));
        let summary = separate.audit_summary.unwrap();
        assert_eq!(summary.empirical, EmpiricalResult::Agreement);
        assert_eq!(
            summary.tested_domain.witness_obligation.as_deref(),
            Some(joint)
        );
        assert_eq!(summary.tested_domain.profiled.len(), 2);
        for independent in [
            "where x >= -1\nwhere y >= 0",
            "where x >= -1 and y >= 0",
            "where x <= 3 <= y",
        ] {
            let separate = library.replace("predict r", &format!("{independent}\npredict r"));
            assert_eq!(status(&run(&separate, "")), AuditStatus::Consistent);
        }
        for coupling in [
            "where x == y",
            "param z in [-10,10] where y == z where z == x",
            "where x > 4 or y < 4",
        ] {
            let coupled = library.replace("predict r", &format!("{coupling}\npredict r"));
            let report = run(&coupled, "");
            assert_eq!(status(&report), AuditStatus::Contradicted);
            assert_eq!(report.findings["first"].disposition.class_key(), "compared");
            assert_eq!(report.findings[joint].disposition.class_key(), "conflict");
            let summary = report.audit_summary.unwrap();
            assert_eq!(summary.empirical, EmpiricalResult::Conflict);
            assert!(summary.tested_domain.witness_obligation.is_none());
        }
    }
}

#[test]
fn named_controls_share_inherited_constraints_but_not_unrelated_names() {
    let library = r#"
role r
role s
measurement a: r = 0 +- 1
measurement b: s = 6 +- 1
theory common { param z in [-10,10] }
theory proposal extends common { where z == 0 predict r = 0 }
theory control extends common { where z == 6 predict s = 6 }
compare reference_check: b ~ control accept chi2 <= 1 by consistency_graph
scope frozen { check trial: a accept chi2 <= 1 check reference_check }
"#;
    let coupled = run(library, "");
    assert_eq!(number(&coupled, "frozen::trial", "witness.z"), q_int(0));
    assert_eq!(number(&coupled, "reference_check", "witness.z"), q_int(6));
    assert_eq!(
        coupled.audit_summary.unwrap().empirical,
        EmpiricalResult::Undetermined
    );
    let independent = run(
        &library.replace("control extends common {", "control { param z in [-10,10]"),
        "",
    );
    assert_eq!(
        independent.audit_summary.unwrap().empirical,
        EmpiricalResult::Agreement
    );
}

#[test]
fn named_checks_must_coordinate_a_shared_prediction_shift() {
    let library = r#"
role r
role s
measurement a: r = 4 +- 1
measurement b: s = -4 +- 1
assumption calibration.drift: calibration
bounded drift: abs(delta) <= 8 assuming calibration.drift
theory proposal {
    predict r = 0 shared drift along 1
    predict s = 0 shared drift along 1
}
compare first: a ~ proposal accept chi2 <= 1 by consistency_graph
scope frozen { check first check right: b accept chi2 <= 1 }
"#;
    let report = run(library, "");
    assert_eq!(status(&report), AuditStatus::Contradicted);
    assert_eq!(
        number(&report, "first", "witness.systematic.drift"),
        q_int(-4)
    );
    assert_eq!(
        number(&report, "frozen::right", "witness.systematic.drift"),
        q_int(4)
    );
    assert_eq!(
        bounds(&report, "frozen::global_joint", "chi2_min").lo,
        q_int(32)
    );
    assert_eq!(
        report.audit_summary.unwrap().empirical,
        EmpiricalResult::Conflict
    );
    let separate = run(
        &library.replace("predict s = 0 shared drift along 1", "predict s = -4"),
        "",
    );
    assert_eq!(status(&separate), AuditStatus::SystematicsLimited);
    assert_eq!(
        separate.audit_summary.unwrap().empirical,
        EmpiricalResult::Agreement
    );
}

#[test]
fn named_comparison_preserves_the_linked_witness() {
    let library = SCOPES.replace("= 5", "= 2").replace(
        "check right: b accept chi2 <= 1",
        "check right: b accept chi2 <= 1\n    check control_check",
    ) + NAMED_CONTROL;
    let report = run(&library, THEORY);
    assert_eq!(status(&report), AuditStatus::Consistent);
    assert_eq!(
        report.findings["control_check"].disposition.class_key(),
        "compared"
    );
    let id = "frozen::shared_witness";
    let shared = &report.findings[id];
    assert_eq!(shared.disposition.class_key(), "compared");
    assert_eq!(number(&report, id, "witness.x"), q_from_str("3/2").unwrap());
    assert!(shared.assumptions.contains("stat.control"));
}

#[test]
fn coupled_named_comparisons_withhold_the_shared_witness() {
    let same_theory = SCOPES
        .replace("chi2 <= 1", "chi2 <= 0")
        .replace("check right: b accept chi2 <= 0", "check other_check")
        + THEORY
        + "\ncompare other_check: b ~ proposal accept chi2 <= 0 by consistency_graph";
    let shared_offset = r#"
role r
nuisance offset: Dimensionless ~ gaussian(sigma = 5)
measurement a: r {
    value 4
    noise gaussian(sigma = 1)
    shared offset along 1
}
measurement b: r {
    value -4
    noise gaussian(sigma = 1)
    shared offset along 1
}
theory control { predict r = 0 }
compare other_check: b ~ control accept chi2 <= 1 by bounded_gaussian
scope frozen {
    share witness with companion
    check left: a accept chi2 <= 1
}
scope companion { check other_check }
"#;
    for (library, candidate, status_expected, joint_expected) in [
        (
            same_theory.as_str(),
            "",
            AuditStatus::Contradicted,
            "conflict",
        ),
        (
            shared_offset,
            "theory proposal { predict r = 0 }",
            AuditStatus::Unresolved,
            "unresolved",
        ),
    ] {
        let report = run(library, candidate);
        assert_eq!(status(&report), status_expected);
        assert_eq!(
            report.findings["other_check"].disposition.class_key(),
            "compared"
        );
        let witness = &report.findings["frozen::shared_witness"];
        assert_eq!(witness.disposition.class_key(), joint_expected);
        assert!(
            !witness
                .measures
                .keys()
                .any(|key| key.starts_with("witness."))
        );
    }
}

#[test]
fn named_comparisons_require_a_shared_free_parameter_witness() {
    let library = SCOPES.replace("= 5", "= 2").replace(
        "check right: b accept chi2 <= 1",
        "check right: b accept chi2 <= 1\n    check p1\n    check p2",
    ) + r#"
measurement c: r = 0 +- 1
measurement d: r = 8 +- 1
theory control { param z in [0, 8] predict r = z }
compare p1: c ~ control accept chi2 <= 0 by consistency_graph
compare p2: d ~ control accept chi2 <= 0 by consistency_graph
"#;
    let id = "frozen::shared_witness";
    let inherited = library.replace("d ~ control", "d ~ extended_control")
        + "\ntheory extended_control extends control { override predict r = z }";
    let overridden = library
        .replace("z in [0, 8]", "z in [0, 0]")
        .replace("d ~ control", "d ~ control at z = 8");
    let scalar_binder = library.replace("predict r = z", "predict r(z) = z");
    for coupled in [&library, &inherited, &overridden, &scalar_binder] {
        let report = run(coupled, THEORY);
        assert_eq!(status(&report), AuditStatus::Unresolved);
        assert_eq!(number(&report, "p1", "witness.z"), q_int(0));
        assert_eq!(number(&report, "p2", "witness.z"), q_int(8));
        assert_eq!(report.findings[id].disposition.class_key(), "unresolved");
    }

    let independent = library.replace("d ~ control", "d ~ other")
        + "\ntheory other { param z in [0, 8] predict r = z }";
    let fixed = library
        .replace("param z in [0, 8] predict r = z", "predict r = 0")
        .replace("d: r = 8", "d: r = 0");
    let unobserved = fixed.replace(
        "theory control { predict r = 0 }",
        "role extra\ntheory control { param z in [0, 8] predict r = 0 predict extra = z }",
    );
    let singleton = library
        .replace("z in [0, 8]", "z in [0, 0]")
        .replace("d: r = 8", "d: r = 0");
    for library in [independent, fixed, unobserved, singleton] {
        let report = run(&library, THEORY);
        assert_eq!(status(&report), AuditStatus::Consistent);
        assert_eq!(report.findings[id].disposition.class_key(), "compared");
        assert_eq!(number(&report, id, "witness.x"), q_from_str("3/2").unwrap());
    }
}

fn selected_vector_report(
    prediction: &str,
    selectors: &str,
    flags: [&str; 2],
    coord: &str,
) -> Report {
    let library = SCOPES.replace("= 5", "= 2").replace(
        "check right: b accept chi2 <= 1",
        "check right: b accept chi2 <= 1\n    check p1\n    check p2",
    ) + r#"
role extra
role pick
artifact bins: Axes from "rows.json"
artifact tab: Table[Dimensionless, Dimensionless] from "flags.json" axes bins
measurement c: Vector[bins, Dimensionless] {
    value 0
    noise gaussian(sigma = 1)
    SELECTORS
}
measurement d: extra = 8 +- 1
theory control { param z in [0, 8] PREDICTION predict extra = z predict pick = 1 }
compare p1: c ~ control accept chi2 <= 0 by consistency_graph
compare p2: d ~ control accept chi2 <= 0 by consistency_graph
"#;
    let library = library
        .replace("SELECTORS", selectors)
        .replace("PREDICTION", prediction);
    let axes = serde_json::to_vec(&serde_json::json!({
        "schema_version": "plumb.axis_manifest/v1",
        "id": "masked_roles",
        "items": [
            {"id": "first", "role": "r", "unit": "Dimensionless", "coordinate": coord},
            {"id": "second", "role": "extra", "unit": "Dimensionless", "coordinate": ""}
        ]
    }))
    .unwrap();
    let axes_sha = plumb::evidence::sha256_hex(&axes);
    let table = serde_json::to_vec(&serde_json::json!({
        "schema_version": "plumb.table/v1",
        "id": "mask_flags",
        "axis_manifest_sha256": axes_sha,
        "columns": ["keep", "valid"],
        "rows": [
            {"label": "first", "values": {"keep": flags[0], "valid": "1"}},
            {"label": "second", "values": {"keep": flags[1], "valid": "1"}}
        ]
    }))
    .unwrap();
    let mut store = MemoryStore::default();
    store.insert_path("rows.json", axes_sha, axes);
    store.insert_path("flags.json", plumb::evidence::sha256_hex(&table), table);
    audit_with_modules(
        &[SourceFile::new("proposal.plumb", THEORY)],
        &BTreeMap::from([(
            "referee".into(),
            SourceFile::with_id(FileId(1), "referee.plumb", &library),
        )]),
        &store,
        "proposal",
        "frozen",
        None,
    )
}

const MASK: &str = r#"select mask covariate tab["keep"] == 1"#;
const MODEL_SELECT: &str = r#"select model coordinate tab["keep"] == pick"#;

#[test]
fn named_comparison_reads_only_selected_vector_roles() {
    for (flags, verdict, disposition) in [
        (["1", "0"], AuditStatus::Consistent, "compared"),
        (["0", "1"], AuditStatus::Unresolved, "unresolved"),
    ] {
        let report = selected_vector_report("predict r = 0", MASK, flags, "");
        let id = "frozen::shared_witness";
        assert_eq!(status(&report), verdict, "{:?}", report.findings);
        assert_eq!(report.findings[id].disposition.class_key(), disposition);
        assert_eq!(report.findings["p1"].measures["n_selected"], "1");
        assert_eq!(number(&report, "p2", "witness.z"), q_int(8));
        if verdict == AuditStatus::Consistent {
            assert_eq!(number(&report, id, "witness.x"), q_from_str("3/2").unwrap());
        } else {
            assert_eq!(number(&report, "p1", "witness.z"), q_int(0));
        }
    }
}

#[test]
fn shared_witness_tracks_arm_binders_without_a_row_coordinate() {
    for (coord, verdict, disposition) in [
        ("", AuditStatus::Unresolved, "unresolved"),
        ("z=0", AuditStatus::Consistent, "compared"),
    ] {
        let report = selected_vector_report("predict r(z) = z", MASK, ["1", "0"], coord);
        assert_eq!(status(&report), verdict, "{:?}", report.findings);
        assert_eq!(number(&report, "p2", "witness.z"), q_int(8));
        assert_eq!(report.findings["p1"].disposition.class_key(), "compared");
        if coord.is_empty() {
            assert_eq!(number(&report, "p1", "witness.z"), q_int(0));
        }
        assert_eq!(
            report.findings["frozen::shared_witness"]
                .disposition
                .class_key(),
            disposition
        );
    }
}

#[test]
fn shared_witness_uses_model_coordinates_in_either_selector_order() {
    let mask = r#"select mask covariate tab["valid"] == 1"#;
    for selectors in [
        format!("{mask}\n{MODEL_SELECT}"),
        format!("{MODEL_SELECT}\n{mask}"),
    ] {
        let report = selected_vector_report("predict r = 0", &selectors, ["1", "0"], "");
        assert_eq!(
            status(&report),
            AuditStatus::Consistent,
            "{:?}",
            report.findings
        );
        assert_eq!(report.findings["p1"].measures["n_selected"], "1");
        assert_eq!(report.findings["p1"].disposition.class_key(), "compared");
        assert_eq!(number(&report, "p2", "witness.z"), q_int(8));
        assert_eq!(
            report.findings["frozen::shared_witness"]
                .disposition
                .class_key(),
            "compared"
        );
    }
}

#[test]
fn independent_fit_preserves_scope_certificates_and_premises() {
    let mut store = MemoryStore::default();
    let axis = |id: &str| {
        serde_json::json!({
            "schema_version": "plumb.axis_manifest/v1",
            "id": "manifest",
            "items": [{"id": id, "role": "fit_role", "unit": "km", "coordinate": ""}]
        })
        .to_string()
        .into_bytes()
    };
    for (path, bytes) in [
        ("rows.json", axis("point")),
        ("parameters.json", axis("p")),
        ("design.csv", b"1\n".to_vec()),
    ] {
        store.insert_path(path, plumb::evidence::sha256_hex(&bytes), bytes);
    }
    let fit = r#"
role fit_role: m
assumption stat.control: statistical
artifact rows_axis: Axes from "rows.json"
artifact parameters: Axes from "parameters.json"
artifact design: CSV layout matrix from "design.csv" axes parameters, rows_axis
measurement point: fit_role as m {
    value 2000 m
    noise gaussian(sigma = 10 m) assuming stat.control
}
fit result: point ~ linear(design) emit(t:fit_role=q["p"]) accept q["p"] == 2 km by validated_gls
"#;
    let linked = SCOPES.replace("= 5", "= 2").replace(
        "check right: b accept chi2 <= 1",
        "check right: b accept chi2 <= 1\n    check result",
    );
    let local = r#"
role r
measurement a: r = 1 +- 1
measurement b: r = 2 +- 1
scope frozen {
    check left: a accept chi2 <= 1
    check right: b accept chi2 <= 1
    check result
    accept q_dmap <= 0
}
"#;
    let audit_fit = |scope: &str, theory: &str| {
        audit_with_modules(
            &[SourceFile::new("proposal.plumb", theory)],
            &BTreeMap::from([(
                "referee".into(),
                SourceFile::with_id(FileId(1), "referee.plumb", format!("{scope}{fit}")),
            )]),
            &store,
            "proposal",
            "frozen",
            None,
        )
    };
    for (scope, expected_status, id, measure, expected, class) in [
        (
            linked.as_str(),
            AuditStatus::Consistent,
            "frozen::shared_witness",
            "witness.x",
            "3/2",
            "compared",
        ),
        (
            local,
            AuditStatus::Contradicted,
            "frozen::q_dmap",
            "q_dmap",
            "1/2",
            "conflict",
        ),
    ] {
        let report = audit_fit(scope, THEORY);
        assert_eq!(status(&report), expected_status);
        assert_eq!(
            report.findings["result"].disposition.class_key(),
            "compared"
        );
        assert_eq!(report.findings[id].disposition.class_key(), class);
        let value = if measure == "q_dmap" {
            bounds(&report, id, measure).lo
        } else {
            number(&report, id, measure)
        };
        assert_eq!(value, q_from_str(expected).unwrap());
        assert!(report.findings[id].assumptions.contains("stat.control"));
    }
    let coupled = audit_fit(
        &linked.replace(
            "check right: b accept chi2 <= 1",
            "check right: point accept chi2 <= 1",
        ),
        "theory proposal { param x in [0, 8] predict r = x predict fit_role = 2000 m }",
    );
    assert_eq!(status(&coupled), AuditStatus::Unresolved);
    assert_eq!(
        coupled.findings["result"].disposition.class_key(),
        "compared"
    );
    assert_eq!(
        coupled.findings["frozen::shared_witness"]
            .disposition
            .class_key(),
        "unresolved"
    );
}

#[test]
fn shared_witness_requires_a_certified_companion_contour() {
    let library = r#"
role r
assumption stat.published: statistical
assumption regime.fit: regime
measurement anchor: r = 5 +- 1
inference contour: r {
    noise published_interval(lower = -1, upper = UPPER, level = 0.9) assuming stat.published
    conditioned on published_fit requires regime.fit
}
scope frozen {
    share witness with companion
    check anchor_block: anchor accept chi2 <= 1
}
scope companion {
    allow regime.fit
    check contour_block: contour by exclusion_contour
}
"#;
    let proposal = "theory proposal { param x in [0, 8] assume regime.fit predict r = x }";
    let disjoint = run(&library.replace("UPPER", "1"), proposal);
    assert_eq!(status(&disjoint), AuditStatus::Contradicted);
    assert_eq!(
        bounds(&disjoint, "companion::contour_block", "param.x").hi,
        q_int(1)
    );
    assert!(bounds(&disjoint, "frozen::anchor_block", "param.x").lo > q_int(1));
    let joint = &disjoint.findings["frozen::shared_witness"];
    assert_eq!(joint.disposition.class_key(), "conflict");
    assert!(joint.assumptions.contains("stat.published"));
    assert!(!joint.measures.contains_key("witness.x"));

    let unresolved = run(&library.replace("UPPER", "4"), proposal);
    assert_eq!(status(&unresolved), AuditStatus::Unresolved);
    assert_eq!(
        unresolved.findings["companion::contour_block"]
            .disposition
            .class_key(),
        "unresolved"
    );
    let joint = &unresolved.findings["frozen::shared_witness"];
    assert_eq!(joint.disposition.class_key(), "unresolved");
    assert!(!joint.measures.contains_key("chi2_with_sys.hi"));
    assert!(!joint.measures.contains_key("witness.x"));

    let passing = library.replace("UPPER", "8");
    let note = passing.replace(
        "check contour_block: contour by exclusion_contour",
        "note \"Published contour context\"",
    );
    for (library, has_contour) in [(passing, true), (note, false)] {
        let report = run(&library, proposal);
        assert_eq!(status(&report), AuditStatus::Consistent);
        let joint = &report.findings["frozen::shared_witness"];
        assert_eq!(joint.disposition.class_key(), "compared");
        assert_eq!(joint.assumptions.contains("stat.published"), has_contour);
        assert_eq!(
            number(&report, "frozen::shared_witness", "witness.x"),
            q_int(5)
        );
    }
}

#[test]
fn linked_published_contours_certify_a_shared_witness() {
    let library = r#"
role r
assumption stat.published: statistical
assumption stat.companion: statistical
inference a: r {
    noise published_interval(lower = -1, upper = 8, level = 0.9) assuming stat.published
}
inference b: r {
    noise published_interval(lower = 0, upper = 9, level = 0.9) assuming stat.companion
}
scope frozen {
    check first: a by exclusion_contour
    share witness with companion
}
scope companion {
    check second: b by exclusion_contour
}
"#;
    let single = library.replace("share witness with companion\n}\nscope companion {", "");
    let single = run(&single, THEORY);
    assert_eq!(status(&single), AuditStatus::Consistent);

    let linked = run(library, THEORY);
    assert_eq!(status(&linked), AuditStatus::Consistent);
    let joint = &linked.findings["frozen::shared_witness"];
    assert_eq!(joint.disposition.class_key(), "compared");
    assert!(joint.assumptions.contains("stat.published"));
    assert!(joint.assumptions.contains("stat.companion"));
    assert_eq!(
        joint.measures["joint.endpoints"],
        "companion::second,frozen::first"
    );

    for (lower, verdict) in [
        ("1", AuditStatus::Unresolved),
        ("9", AuditStatus::Contradicted),
    ] {
        let bounds = format!("lower = {lower}, upper = 10");
        let report = run(&library.replace("lower = 0, upper = 9", &bounds), THEORY);
        assert_eq!(status(&report), verdict);
        assert_eq!(
            report.findings["frozen::shared_witness"]
                .disposition
                .class_key(),
            "unresolved"
        );
    }
    let report = run(
        &library.replace(
            "scope companion {",
            "scope companion { open missing \"No data\"",
        ),
        THEORY,
    );
    assert_eq!(status(&report), AuditStatus::Incomplete);
    assert_eq!(
        report.findings["frozen::shared_witness"]
            .disposition
            .class_key(),
        "unresolved"
    );
}

#[test]
fn repeated_observation_cuts_have_the_same_witness_within_and_across_scopes() {
    let split = SCOPES
        .replace(
            "check left: a accept chi2 <= 1",
            "check left: a accept a.chi2 <= 9",
        )
        .replace(
            "check right: b accept chi2 <= 1",
            "check right: a accept a.chi2 <= 1",
        );
    let together = split.replace(
        "share witness with companion",
        "check right: a accept a.chi2 <= 1",
    );
    for (proposal, expected) in [
        (THEORY, AuditStatus::Consistent),
        (
            "theory proposal { predict r = 3 }",
            AuditStatus::Contradicted,
        ),
    ] {
        let local = run(&together, proposal);
        let linked = run(&split, proposal);
        assert_eq!(status(&local), expected);
        assert_eq!(status(&linked), expected);
        assert_eq!(local.coverage, linked.coverage);
        let global = &local.findings["frozen::global_joint"];
        let shared = &linked.findings["frozen::shared_witness"];
        assert_eq!(global.disposition, shared.disposition);
        assert_eq!(global.observed, shared.observed);
        assert_eq!(global.observed.len(), 1);
        if expected == AuditStatus::Consistent {
            assert_eq!(global.measures["witness.x"], shared.measures["witness.x"]);
        } else {
            assert_eq!(shared.disposition.class_key(), "conflict");
        }
    }
}

#[test]
fn open_companion_obligation_withholds_the_shared_witness() {
    let noted = SCOPES.replace("= 5", "= 2").replace(
        "check right: b accept chi2 <= 1",
        "check right: b accept chi2 <= 1\n    note depth \"A deeper probe is needed.\"",
    );
    let report = run(&noted, THEORY);
    assert_eq!(status(&report), AuditStatus::Consistent);
    let shared = &report.findings["frozen::shared_witness"];
    assert_eq!(shared.disposition.class_key(), "compared");
    assert!(shared.measures.contains_key("witness.x"));

    let report = run(&noted.replace("note depth", "open depth"), THEORY);
    assert_eq!(status(&report), AuditStatus::Incomplete);
    assert_eq!(report.coverage.incomplete, Some(1));
    let shared = &report.findings["frozen::shared_witness"];
    assert_eq!(shared.disposition.class_key(), "unresolved");
    assert!(
        !shared
            .measures
            .keys()
            .any(|key| key.starts_with("witness."))
    );
}

#[test]
fn a_companions_named_open_check_withholds_the_shared_witness() {
    let library = SCOPES.replace("= 5", "= 2").replace(
        "check right: b accept chi2 <= 1",
        "check right: b accept chi2 <= 1\n    check depth",
    ) + "\nscope deeper { open depth \"A deeper probe is needed.\" }\n";
    let report = run(&library, THEORY);
    assert_eq!(status(&report), AuditStatus::Incomplete);
    assert_eq!(
        report.findings["depth"].disposition.class_key(),
        "unassessed"
    );
    let shared = &report.findings["frozen::shared_witness"];
    assert_eq!(shared.disposition.class_key(), "unresolved");
    assert!(!shared.measures.contains_key("chi2_with_sys.hi"));
    assert!(
        !shared
            .measures
            .keys()
            .any(|key| key.starts_with("witness."))
    );
}

#[test]
fn formatter_and_selective_scope_dependencies_keep_the_link() {
    let source = SCOPES
        .replace("with companion", "with referee.companion")
        .replace(
            "check left: a accept chi2 <= 1",
            "alpha 0.05\n check left: a accept chi2 <= alpha\n note caveat \"explanation\"",
        );
    let library = SourceFile::with_id(FileId(1), "referee.plumb", &source);
    let parsed = parse(&library);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let canonical = format(&parsed.module, &library);
    let formatted = SourceFile::new("formatted.plumb", &canonical);
    let again = parse(&formatted);
    assert_eq!(canonical, format(&again.module, &formatted));
    assert_eq!(dump(&parsed.module), dump(&again.module));

    // A selective import of the primary scope also resolves its locally declared companion.
    let report = check_with_modules(
        &[SourceFile::new("entry.plumb", "import referee (frozen)")],
        &BTreeMap::from([("referee".into(), library)]),
        &MemoryStore::default(),
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert!(report.scope_notes.is_empty());
    let qualified = run(&source.replace("= 5", "= 2"), THEORY);
    assert_eq!(status(&qualified), AuditStatus::Consistent);
    assert_eq!(qualified.scope_notes["frozen"].len(), 1);
}

const ROUTE: &str = r#"
role r
role deeper
role unused
assumption regime.compression: regime
inference base: r = 1 +- 1 { conditioned on compressed requires regime.compression }
inference irrelevant: unused = 90 +- 1 { conditioned on compressed requires regime.compression }
measurement other: r = 1 +- 1
measurement deep: deeper = 5 +- 1 { supersedes base when not regime.compression }
measurement unused_deep: unused = 90 +- 1 { supersedes irrelevant when not regime.compression }
scope frozen {
    check baseline: base accept chi2 <= 1
    check counter: other accept chi2 <= 1
}
"#;
const TIER_THEORY: &str = "theory proposal { param x in [0, 8] predict r = x predict deeper = x }";

#[test]
fn supersession_checks_the_active_observation_at_the_joint_witness() {
    let pass = run(&ROUTE.replace("= 5", "= 2"), TIER_THEORY);
    assert_eq!(status(&pass), AuditStatus::Consistent);
    let theta = number(&pass, "frozen::global_joint", "witness.x");
    assert!((q_int(1)..=q_int(2)).contains(&theta));
    assert!(
        pass.findings["frozen::global_joint"]
            .observed
            .iter()
            .any(|o| o.name == "deep")
    );
    assert!(
        !pass.findings["frozen::global_joint"]
            .observed
            .iter()
            .any(|o| o.name == "base" || o.name == "unused_deep")
    );
    let conflict = run(ROUTE, TIER_THEORY);
    assert_eq!(status(&conflict), AuditStatus::Contradicted);
    assert_eq!(
        conflict.findings["frozen::baseline"]
            .disposition
            .class_key(),
        "compared"
    );
    assert_eq!(
        conflict.findings["frozen::global_joint"]
            .disposition
            .class_key(),
        "conflict"
    );
    let ambiguous = run(
        &format!(
            "{ROUTE}\nmeasurement alternate: deeper = 5 +- 1 {{ supersedes base when not regime.compression }}"
        ),
        TIER_THEORY,
    );
    assert_eq!(status(&ambiguous), AuditStatus::Incomplete);
    assert!(
        matches!(&ambiguous.findings["frozen::baseline"].disposition,
        plumb::domain::Disposition::Blocked { reason: RefusalReason::IncompatibleConditioning, detail, .. }
        if detail.contains("ambiguous supersession"))
    );
}

#[test]
fn an_uncertified_routed_contour_withholds_the_local_joint_witness() {
    let library = r#"
role r
assumption regime.compression: regime
assumption stat.published: statistical
inference base: r {
    noise published_interval(lower = -1, upper = 8, level = 0.9) assuming stat.published
    conditioned on compressed requires regime.compression
}
inference deep: r {
    noise published_interval(lower = -1, upper = UPPER, level = 0.9) assuming stat.published
    supersedes base when not regime.compression
}
measurement a: r = 5 +- 1
measurement b: r = 5 +- 1
scope frozen {
    check contour: base by exclusion_contour
    check first: a accept chi2 <= 1
    check second: b accept chi2 <= 1
}
"#;
    let disjoint = run(&library.replace("UPPER", "1"), THEORY);
    assert_eq!(status(&disjoint), AuditStatus::Contradicted);
    assert_eq!(
        disjoint.findings["frozen::contour"].observed[0].name,
        "deep"
    );
    assert_eq!(bounds(&disjoint, "frozen::contour", "param.x").hi, q_int(1));
    assert!(bounds(&disjoint, "frozen::first", "param.x").lo > q_int(1));
    let joint = &disjoint.findings["frozen::global_joint"];
    assert_eq!(joint.disposition.class_key(), "conflict");
    assert!(joint.assumptions.contains("stat.published"));
    assert!(!joint.measures.contains_key("witness.x"));

    let unresolved = run(&library.replace("UPPER", "4"), THEORY);
    let contour = &unresolved.findings["frozen::contour"];
    assert_eq!(contour.disposition.class_key(), "unresolved", "{contour:?}");
    assert_eq!(contour.observed[0].name, "deep");
    assert_eq!(status(&unresolved), AuditStatus::Unresolved);
    let joint = &unresolved.findings["frozen::global_joint"];
    assert_eq!(joint.disposition.class_key(), "unresolved", "{joint:?}");
    assert!(!joint.measures.contains_key("witness.x"));

    let passing = run(&library.replace("UPPER", "8"), THEORY);
    assert_eq!(status(&passing), AuditStatus::Consistent);
    let joint = &passing.findings["frozen::global_joint"];
    assert_eq!(joint.disposition.class_key(), "compared");
    assert!(joint.assumptions.contains("stat.published"));
    assert_eq!(
        number(&passing, "frozen::global_joint", "witness.x"),
        q_int(5)
    );
}

#[test]
fn chained_supersession_checks_the_final_tier_and_all_its_budgets() {
    let chain = ROUTE
        .replace(
            "measurement deep: deeper = 5 +- 1 { supersedes base when not regime.compression }",
            r#"inference middle: deeper = 5 +- 1 {
    conditioned on middle_fit requires regime.compression
    supersedes base when not regime.compression
}
measurement deep: deeper = 1 +- 1 { supersedes middle when not regime.compression }"#,
        )
        .replace(
            "    check counter:",
            "    check final_tier: deep accept chi2 <= 1\n    check counter:",
        );
    let report = run(&chain, TIER_THEORY);
    assert_eq!(
        status(&report),
        AuditStatus::Consistent,
        "{:?}",
        report.findings
    );
    assert!(
        report.findings["frozen::baseline"].measures["supersession"]
            .as_str()
            .unwrap()
            .contains("middle -> deep")
    );
    let all = &report.findings["frozen::global_joint"];
    assert!(
        all.measures["joint.blocks"]
            .as_str()
            .unwrap()
            .contains("frozen::final_tier")
    );
    assert!(
        all.measures["joint.blocks"]
            .as_str()
            .unwrap()
            .contains("frozen::baseline")
    );
    let x = number(&report, "frozen::global_joint", "witness.x");
    assert!((q_int(0)..=q_int(2)).contains(&x));
}

#[test]
fn predictive_surplus_uses_the_routed_baseline_conflict() {
    let routed = ROUTE
        .replace(
            "measurement deep: deeper",
            "claim calibration: 1 == 1 by exact_rational\nmeasurement deep: deeper",
        )
        .replace(
            "{ supersedes base when not regime.compression }",
            "{ derived from calibration\n supersedes base when not regime.compression }",
        )
        .replace(
            "scope frozen {",
            "theory reference { predict r = 1 predict deeper = 0 }\nscope frozen {\n    baseline reference",
        );
    let direct = routed.replace("check baseline: base ", "check baseline: deep ");
    let proposal =
        "theory proposal extends reference { param x in [0, 8] override predict deeper = x }";
    let promoted = run(&routed, proposal);
    let explicit = run(&direct, proposal);
    assert_eq!(status(&promoted), AuditStatus::Accommodation);
    assert_eq!(status(&explicit), AuditStatus::Accommodation);
    let summary = promoted.audit_summary.unwrap();
    assert_eq!(summary, explicit.audit_summary.unwrap());
    let accommodation = summary.accommodation.unwrap();
    assert_eq!(accommodation.parameters, ["x"]);
    assert_eq!(accommodation.conflict_core, ["deep"]);
}

#[test]
fn baseline_replay_never_uses_conflicts_behind_failed_upstreams() {
    let library = r#"
role r
role s
measurement a: r = 2 +- 1
measurement b: s = 4 +- 1
theory reference { predict r = 0 predict s = 0 }
scope frozen {
    baseline reference
    check second: b accept chi2 <= 1 after first
    check first: a accept chi2 <= 1
}
"#;
    let baseline = audit(library, "", "reference");
    assert_eq!(status(&baseline), AuditStatus::Contradicted);
    assert_eq!(
        baseline.findings["frozen::first"].disposition.class_key(),
        "conflict"
    );
    assert!(matches!(
        &baseline.findings["frozen::second"].disposition,
        plumb::domain::Disposition::Blocked {
            reason: RefusalReason::BlockedByUpstream,
            blocked_by: Some(id),
            ..
        } if id == "frozen::first"
    ));

    let proposal = "theory proposal extends reference {
        param x in [0, 8] param y in [0, 8]
        override predict r = x override predict s = y
    }";
    let candidate = run(library, proposal);
    assert_eq!(
        candidate.findings["frozen::second"].disposition.class_key(),
        "compared"
    );
    assert_eq!(status(&candidate), AuditStatus::Accommodation);
    let accommodation = candidate.audit_summary.unwrap().accommodation.unwrap();
    assert_eq!(accommodation.parameters, ["x"]);
    assert_eq!(accommodation.conflict_core, ["a"]);

    let candidate = run(
        library,
        "theory proposal extends reference { param y in [0, 8] override predict r = 2 override predict s = y }",
    );
    assert_eq!(
        candidate.findings["frozen::second"].disposition.class_key(),
        "compared"
    );
    assert_eq!(status(&candidate), AuditStatus::Unresolved);
    assert!(candidate.audit_summary.unwrap().accommodation.is_none());
}

#[test]
fn baseline_replay_follows_derived_observations_through_failed_calibration() {
    let library = r#"
role r
role s
measurement a: r = 2 +- 1
claim calibration: 1 == 1 by exact_rational
measurement b: s = 4 +- 1 { derived from calibration }
theory reference { predict r = 0 predict s = 0 }
scope frozen {
    baseline reference
    check second: b accept chi2 <= 1
    check calibration after first
    check first: a accept chi2 <= 1
}
"#;
    let baseline = audit(library, "", "reference");
    assert_eq!(status(&baseline), AuditStatus::Contradicted);
    for (id, upstream) in [
        ("calibration", "frozen::first"),
        ("frozen::second", "calibration"),
    ] {
        assert!(
            matches!(
                &baseline.findings[id].disposition,
                plumb::domain::Disposition::Blocked {
                    reason: RefusalReason::BlockedByUpstream,
                    blocked_by: Some(blocker),
                    ..
                } if blocker == upstream
            ),
            "{:?}",
            baseline.findings[id]
        );
    }

    let report = run(
        library,
        "theory proposal extends reference {
        param x in [0, 8] param y in [0, 8]
        override predict r = x override predict s = y
    }",
    );
    assert_eq!(
        report.findings["frozen::second"].disposition.class_key(),
        "compared"
    );
    assert_eq!(status(&report), AuditStatus::Accommodation);
    let accommodation = report.audit_summary.unwrap().accommodation.unwrap();
    assert_eq!(accommodation.parameters, ["x"]);
    assert_eq!(accommodation.conflict_core, ["a"]);
}

#[test]
fn companion_grants_stay_with_their_own_scope() {
    let library = SCOPES
        .replace(
            "role r",
            "role r\nassumption regime.compression: regime",
        )
        .replace(
            "measurement b: r = 5 +- 1",
            "inference b: r = 1 +- 1 { conditioned on compressed requires regime.compression }\nclaim named_check: 1 == 1 by exact_rational",
        )
        .replace(
            "check right: b accept chi2 <= 1",
            "check right: b accept chi2 <= 1\n    check named_check after right",
        );
    let candidate = "theory proposal { param x in [0, 8] assume regime.compression predict r = x }";
    let permitted = run(
        &library.replace(
            "scope companion {",
            "scope companion { allow regime.compression",
        ),
        candidate,
    );
    assert_eq!(status(&permitted), AuditStatus::Consistent);
    assert_eq!(
        permitted.findings["frozen::shared_witness"]
            .disposition
            .class_key(),
        "compared"
    );
    assert_eq!(
        permitted.findings["named_check"].disposition.class_key(),
        "conditional_result"
    );

    let refused = run(
        &library.replace("scope frozen {", "scope frozen { allow regime.compression"),
        candidate,
    );
    assert_eq!(status(&refused), AuditStatus::Incomplete);
    assert_eq!(
        refused.findings["companion::right"].disposition.class_key(),
        "blocked"
    );
    assert!(matches!(&refused.findings["named_check"].disposition,
            plumb::domain::Disposition::Blocked { reason: RefusalReason::BlockedByUpstream, blocked_by: Some(name), .. }
            if name == "companion::right"));
    assert!(
        !refused.findings["frozen::shared_witness"]
            .measures
            .contains_key("witness.x")
    );
}

#[test]
fn a_failed_active_replacement_withholds_a_partial_witness() {
    let library = ROUTE.replace(
        "scope frozen {",
        "measurement third: r = 1 +- 1\nscope frozen { check third: third accept chi2 <= 1",
    );
    let report = run(&library, THEORY);
    assert_eq!(status(&report), AuditStatus::Incomplete);
    assert_eq!(
        report.findings["frozen::baseline"].disposition.class_key(),
        "blocked"
    );
    let joint = &report.findings["frozen::global_joint"];
    assert_eq!(joint.disposition.class_key(), "unresolved");
    assert!(!joint.measures.contains_key("witness.x"));
}

#[test]
fn companion_grants_do_not_reduce_primary_price() {
    let library = r#"
role r
role s
assumption calibration.p: regime
measurement a: r = 1 +- 1
inference b: s = 1 +- 1 { conditioned on compressed requires calibration.p }
theory reference {
    assume calibration.p
    predict r = 1
    predict s = 1
}
scope frozen {
    baseline reference
    share witness with companion
    check left: a accept chi2 <= 1
}
scope companion {
    allow calibration.p
    limit free_parameters <= 0, price <= 1
    check right: b accept chi2 <= 1
}
"#;
    let theory =
        "theory proposal { param x in [0, 8] predict r = x predict s = x assuming calibration.p }";
    let report = run(library, theory);
    assert_eq!(
        status(&report),
        AuditStatus::Consistent,
        "{:?}",
        report.findings
    );
    assert_eq!(
        report.findings["frozen::shared_witness"]
            .disposition
            .class_key(),
        "compared"
    );
    let summary = report.audit_summary.unwrap();
    assert_eq!(summary.complexity.dropped_assumptions, 1);
    assert_eq!(summary.complexity.price, 2);
    assert_eq!(summary.study_admission.status, AdmissionStatus::Rejected);
    assert_eq!(
        summary
            .study_admission
            .limits
            .iter()
            .filter(|l| l.exceeded())
            .cloned()
            .collect::<Vec<_>>(),
        [StudyLimit {
            scope: "companion".into(),
            metric: LimitMetric::FreeParameters,
            maximum: 0,
            actual: 1
        }]
    );

    let permitted = run(
        &library
            .replace(
                "baseline reference",
                "baseline reference\n    allow calibration.p",
            )
            .replace("limit free_parameters <= 0, price <= 1", "limit price <= 1"),
        &theory.replace("predict r = x", "predict r = x assuming calibration.p"),
    );
    assert_eq!(status(&permitted), AuditStatus::Consistent);
    assert_eq!(
        permitted
            .audit_summary
            .unwrap()
            .complexity
            .dropped_assumptions,
        0
    );
}

#[test]
fn primary_grants_do_not_bypass_companion_price_limits() {
    let library = r#"
role r
assumption regime.p: regime
measurement a: r = 1 +- 1
measurement b: r = 1 +- 1
measurement c: r = 1 +- 1
theory reference { assume regime.p predict r = 1 }
scope frozen {
    baseline reference
    allow regime.p
    share witness with companion, third
    check left: a accept chi2 <= 1
}
scope companion {
    baseline reference
    limit price <= 0
    check right: b accept chi2 <= 1
}
scope third {
    baseline reference
    limit price <= 0
    check last: c accept chi2 <= 1
}
"#;
    let proposal = "theory proposal { assume regime.p predict r = 1 }";
    let report = run(library, proposal);
    assert_eq!(status(&report), AuditStatus::Consistent);
    assert_eq!(
        report.findings["frozen::shared_witness"]
            .disposition
            .class_key(),
        "compared"
    );
    let summary = report.audit_summary.unwrap();
    assert_eq!(summary.complexity.price, 0);
    assert_eq!(summary.study_admission.status, AdmissionStatus::Rejected);
    assert_eq!(
        summary.study_admission.limits,
        ["companion", "third"].map(|scope| StudyLimit {
            scope: scope.into(),
            metric: LimitMetric::Price,
            maximum: 0,
            actual: 1
        })
    );
}

#[test]
fn companion_free_parameter_limit_uses_its_own_baseline() {
    let library = r#"
role r
measurement a: r = 1 +- 1
measurement b: r = 1 +- 1
theory reference { param x in [0, 8] predict r = x }
theory other { predict r = 1 }
scope frozen {
    baseline reference
    share witness with companion
    check left: a accept chi2 <= 1
}
scope companion {
    baseline other
    limit free_parameters <= 0
    check right: b accept chi2 <= 1
}
"#;
    let proposal = "theory proposal extends reference {}";
    let report = run(library, proposal);
    assert_eq!(status(&report), AuditStatus::Consistent);
    let summary = report.audit_summary.unwrap();
    assert_eq!(summary.complexity.free_parameters, 0);
    assert_eq!(summary.study_admission.status, AdmissionStatus::Rejected);
    assert_eq!(
        summary
            .study_admission
            .limits
            .iter()
            .filter(|l| l.exceeded())
            .cloned()
            .collect::<Vec<_>>(),
        [StudyLimit {
            scope: "companion".into(),
            metric: LimitMetric::FreeParameters,
            maximum: 0,
            actual: 1
        }]
    );

    let allowed = run(
        &library.replace("baseline other", "baseline reference"),
        proposal,
    );
    assert_eq!(status(&allowed), AuditStatus::Consistent);
    assert_eq!(
        allowed.audit_summary.unwrap().study_admission.status,
        AdmissionStatus::WithinLimits
    );
}

#[test]
fn predictive_surplus_in_a_companion_scope_counts() {
    let library = r#"
role r
measurement a: r = 2 +- 1
measurement b: r = 1 +- 1
theory reference { predict r = 0 }
scope frozen {
    baseline reference
    share witness with companion
    check left: a accept chi2 <= 1
}
scope companion {
    check right: b accept chi2 <= 1
}
"#;
    let proposal = "theory proposal { param x in [0, 3] predict r = x }";
    let report = run(library, proposal);
    assert_eq!(
        status(&report),
        AuditStatus::Consistent,
        "{:?}",
        report.findings
    );
    assert_eq!(
        number(&report, "frozen::shared_witness", "witness.x"),
        q_from_str("3/2").unwrap()
    );

    let report = run(&library.replace("b: r = 1", "b: r = 3"), proposal);
    assert_eq!(status(&report), AuditStatus::Accommodation);
    let accommodation = report.audit_summary.unwrap().accommodation.unwrap();
    assert_eq!(accommodation.parameters, ["x"]);
    assert_eq!(accommodation.conflict_core, ["a", "b"]);
}

#[test]
fn companion_baseline_gates_predictive_surplus_in_the_linked_audit() {
    let library = r#"
role r
role s
measurement a: r = 0 +- 1
measurement b: s = 4 +- 1
theory reference { predict r = 0 predict s = 0 }
scope frozen {
    share witness with companion
    check left: a accept chi2 <= 1
}
scope companion {
    baseline reference
    check right: b accept chi2 <= 1
}
"#;
    let proposal = "theory proposal extends reference { param y in [0, 8] override predict s = y }";
    for scope in ["companion", "frozen"] {
        let report = audit_scope(library, proposal, "proposal", scope);
        assert_eq!(status(&report), AuditStatus::Accommodation, "{scope}");
        let accommodation = report.audit_summary.unwrap().accommodation.unwrap();
        assert_eq!(accommodation.parameters, ["y"]);
        assert_eq!(accommodation.conflict_core, ["b"]);
    }
    let with_primary_baseline = library.replace(
        "scope frozen {",
        "theory current extends reference { param y in [0, 8] override predict s = y }
scope frozen {
    baseline current",
    );
    let inherited = run(&with_primary_baseline, "theory proposal extends current {}");
    assert_eq!(status(&inherited), AuditStatus::Accommodation);
    let summary = inherited.audit_summary.unwrap();
    assert_eq!(summary.complexity.free_parameters, 0);
    assert_eq!(summary.accommodation.unwrap().parameters, ["y"]);

    let proposal = proposal.replace("predict s = y", "predict s = y override predict r = y - 4");
    assert_eq!(status(&run(library, &proposal)), AuditStatus::Consistent);
}

#[test]
fn companion_baseline_counts_an_unread_parameter_inherited_from_the_primary_baseline() {
    let library = r#"
role r
measurement a: r = 1 +- 1
measurement b: r = 2 +- 1
theory reference { predict r = 1 }
theory current extends reference { param y in [0, 8] }
scope frozen {
    baseline current
    share witness with companion
    check left: a accept chi2 <= 1
}
scope companion {
    baseline reference
    check right: b accept chi2 <= 1
}
"#;
    for library in [
        library.to_owned(),
        library.replace("    baseline reference\n", ""),
    ] {
        for (scope, free_parameters) in [("companion", 1), ("frozen", 0)] {
            let report = audit_scope(
                &library,
                "theory proposal extends current {}",
                "proposal",
                scope,
            );
            assert_eq!(status(&report), AuditStatus::Unaffected, "{scope}");
            let summary = report.audit_summary.unwrap();
            assert_eq!(summary.unused_parameters, ["y"], "{scope}");
            assert_eq!(
                summary.complexity.free_parameters, free_parameters,
                "{scope}"
            );
        }
    }
}

#[test]
fn parity_uses_the_calibrated_budget_after_profiling_a_shared_offset() {
    let library = r#"
role r
bounded b: abs(delta) <= inf
measurement positive: r {
    value 10
    noise gaussian(sigma = 1)
    shared b along 1
}
measurement negative: r {
    value -10
    noise gaussian(sigma = 1)
    shared b along 1
}
scope frozen {
    alpha 0.05
    check probe: positive, negative accept chi2 <= alpha
}
"#;
    let parity = |library: &str| {
        let report = parity_point_with_modules(
            &[SourceFile::new(
                "proposal.plumb",
                "theory proposal { predict r = 0 }",
            )],
            &BTreeMap::from([(
                "referee".into(),
                SourceFile::with_id(FileId(1), "referee.plumb", library),
            )]),
            &MemoryStore::default(),
            "proposal",
            "frozen",
            &BTreeMap::new(),
        );
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        report
    };
    let conflict = parity(library);
    assert_eq!(
        conflict.findings["frozen::probe"].disposition.class_key(),
        "conflict"
    );
    assert_eq!(
        number(&conflict, "frozen::probe", "chi2_profiled.lo"),
        q_int(200)
    );
    assert_eq!(number(&conflict, "frozen::probe", "chi2.dof"), q_int(2));
    assert!(bounds(&conflict, "frozen::probe", "chi2.cutoff").hi < q_int(6));

    let absorbed = parity(&library.replace("value -10", "value 10"));
    assert_eq!(
        absorbed.findings["frozen::probe"].disposition.class_key(),
        "non_identifiable"
    );
    let fixed = parity(&library.replace("chi2 <= alpha", "chi2 <= 6"));
    assert_eq!(
        fixed.findings["frozen::probe"].disposition.class_key(),
        "conflict"
    );
}

#[test]
fn parity_certifies_a_shared_gaussian_conflict_across_linked_scopes() {
    let library = r#"
role r
nuisance offset: Dimensionless ~ gaussian(sigma = 5)
measurement positive: r {
    value 4
    noise gaussian(sigma = 1)
    shared offset along 1
}
measurement negative: r {
    value -4
    noise gaussian(sigma = 1)
    shared offset along 1
}
scope frozen {
    check first: positive accept chi2 <= 1
    check second: negative accept chi2 <= 1
}
"#;
    let split = library.replace(
        "    check second:",
        "    share witness with companion\n}\nscope companion {\n    check second:",
    );
    let parity = |library: &str, proposal: &str| {
        let report = parity_point_with_modules(
            &[SourceFile::new("proposal.plumb", proposal)],
            &BTreeMap::from([(
                "referee".into(),
                SourceFile::with_id(FileId(1), "referee.plumb", library),
            )]),
            &MemoryStore::default(),
            "proposal",
            "frozen",
            &BTreeMap::from([("x".into(), "0".into())]),
        );
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        report
    };
    let proposal = "theory proposal { param x in [-5, 5] predict r = x }";
    let local = parity(library, proposal);
    let linked = parity(&split, proposal);
    for (report, second) in [(&local, "frozen::second"), (&linked, "companion::second")] {
        for block in ["frozen::first", second] {
            assert_eq!(report.findings[block].disposition.class_key(), "compared");
        }
    }
    let joint = &local.findings["frozen::global_joint"];
    let shared = &linked.findings["frozen::shared_witness"];
    assert_eq!(joint.disposition.class_key(), "conflict");
    assert_eq!(shared.disposition, joint.disposition);
    assert_eq!(
        shared.measures["conflict_core"],
        joint.measures["conflict_core"]
    );
    assert_eq!(shared.measures["chi2"], joint.measures["chi2"]);

    let conditioned = split
        .replace(
            "role r\n",
            "role r\nassumption regime.compression: regime\n",
        )
        .replace(
            "measurement negative: r {",
            "inference negative: r {\n    conditioned on compressed requires regime.compression",
        )
        .replace(
            "scope companion {",
            "scope companion {\n    allow regime.compression",
        );
    let proposal = "theory proposal { param x in [-5, 5] assume regime.compression predict r = x }";
    for report in [parity(&conditioned, proposal), run(&conditioned, proposal)] {
        for block in ["frozen::first", "companion::second"] {
            assert_eq!(report.findings[block].disposition.class_key(), "compared");
        }
        let shared = &report.findings["frozen::shared_witness"];
        assert_eq!(shared.disposition.class_key(), "conflict", "{shared:?}");
        assert_eq!(shared.measures["conflict_core"], "negative,positive");
        assert!(shared.assumptions.contains("regime.compression"));
    }
}

#[test]
fn incomplete_shared_witness_withholds_systematics_limited_feasibility() {
    let library = r#"
role r
role absent
assumption regime.compression: regime
measurement a: r = 3 +- 1 { bounded drift: abs(delta) <= 3 along 1 }
inference b: r = 0 +- 1 { conditioned on compressed requires regime.compression }
measurement deeper: absent = 0 +- 1 { supersedes b when not regime.compression }
scope frozen {
    share witness with companion
    check left: a accept chi2 <= 1
}
scope companion {
    check right: b accept chi2 <= 1
}
"#;
    let proposal = "theory proposal { predict r = 0 }";
    let partial = run(library, proposal);
    assert_eq!(status(&partial), AuditStatus::Incomplete);
    let summary = partial.audit_summary.as_ref().unwrap();
    assert_eq!(
        summary.empirical,
        plumb::domain::EmpiricalResult::Undetermined
    );
    assert_eq!(summary.coverage, plumb::domain::ScopeCoverage::Incomplete);
    assert!(summary.tested_domain.witness_obligation.is_none());
    assert_eq!(
        summary.uncertainty.systematics_limited["frozen::left"].evidence,
        plumb::domain::SystematicsEvidence::FeasibleWitness
    );
    assert_eq!(
        partial.findings["frozen::left"].disposition.class_key(),
        "systematics_limited"
    );
    assert_eq!(
        partial.findings["companion::right"].disposition.class_key(),
        "blocked"
    );
    let joint = &partial.findings["frozen::shared_witness"];
    assert_eq!(joint.disposition.class_key(), "unresolved", "{joint:?}");
    assert!(!joint.measures.contains_key("chi2_with_sys.hi"));
    assert!(!joint.measures.keys().any(|key| key.starts_with("witness.")));

    let complete = run(
        library,
        &proposal.replace("predict r = 0", "predict r = 0 predict absent = 0"),
    );
    assert_eq!(status(&complete), AuditStatus::SystematicsLimited);
    let summary = complete.audit_summary.as_ref().unwrap();
    assert_eq!(summary.empirical, plumb::domain::EmpiricalResult::Agreement);
    assert_eq!(summary.coverage, plumb::domain::ScopeCoverage::Complete);
    assert_eq!(
        summary.tested_domain.witness_obligation.as_deref(),
        Some("frozen::shared_witness")
    );
    assert_eq!(
        summary.uncertainty.systematics_limited["frozen::shared_witness"].evidence,
        plumb::domain::SystematicsEvidence::FeasibleWitness
    );
    assert_eq!(
        complete.findings["frozen::shared_witness"]
            .disposition
            .class_key(),
        "systematics_limited"
    );
    assert_eq!(
        number(&complete, "frozen::shared_witness", "chi2_with_sys.hi"),
        q_int(0)
    );
}

#[test]
fn ordinary_cli_check_includes_scope_notes_in_receipt_and_markdown() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("notes.plumb");
    std::fs::write(
        &source,
        r#"
claim identity: 1 == 1 by exact_rational
scope frozen {
    check identity
    note sample.caveat "The sample is restricted."
}
"#,
    )
    .unwrap();
    let out = dir.path().join("out");
    let result = std::process::Command::new(env!("CARGO_BIN_EXE_plumb"))
        .arg("check")
        .arg(&source)
        .arg("--out")
        .arg(&out)
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let receipt: plumb::domain::Receipt =
        serde_json::from_slice(&std::fs::read(out.join("receipt.json")).unwrap()).unwrap();
    assert_eq!(receipt.body.scope_id, None);
    let notes = &receipt.body.scope_notes["frozen"];
    assert_eq!(notes.len(), 1);
    assert_eq!(notes[0].name.as_deref(), Some("sample.caveat"));
    assert_eq!(notes[0].text, "The sample is restricted.");
    let report = std::fs::read_to_string(out.join("report.md")).unwrap();
    assert!(report.contains("`frozen.sample.caveat` — The sample is restricted."));
}

#[test]
fn q_dmap_requires_two_check_blocks_in_its_own_scope() {
    let library = SCOPES.replace(
        "check left: a accept chi2 <= 1",
        "check left: a accept chi2 <= 1\n    accept q_dmap <= 9",
    );
    let report = run(&library, THEORY);
    assert!(report.findings.is_empty());
    assert!(
        report.diagnostics.iter().any(|diagnostic| {
            diagnostic.code == Code::MissingClause
                && diagnostic.message == "`accept q_dmap` requires at least two check blocks"
        }),
        "{:?}",
        report.diagnostics
    );
}

#[test]
fn unsupported_alpha_cuts_explain_the_joint_cut_syntax() {
    for cut in ["chi2 < alpha", "a.chi2 <= alpha", "chi2 <= 2 * alpha"] {
        let library = SCOPES.replace(
            "check left: a accept chi2 <= 1",
            &format!("alpha 0.05\n    check left: a accept {cut}"),
        );
        let report = run(&library, THEORY);
        assert!(report.findings.is_empty(), "{cut}");
        assert!(
            report.diagnostics.iter().any(|diagnostic| diagnostic.message
                == "calibrated cuts are written `accept chi2 <= alpha` on the block's joint χ²"),
            "{cut}: {:?}",
            report.diagnostics
        );
    }
}

#[test]
fn q_dmap_observation_cut_can_precede_the_scope_q_dmap_policy() {
    let library = r#"
role r
measurement q_dmap: r = 0 +- 1
measurement other: r = 1 +- 1
scope frozen {
    check left: q_dmap accept chi2 <= 4
        accept q_dmap.chi2 <= 4
    check right: other accept chi2 <= 4
    accept q_dmap <= 9
}
"#;
    let report = run(library, THEORY);
    assert_eq!(
        status(&report),
        AuditStatus::Consistent,
        "{:?}",
        report.findings
    );
    assert_eq!(
        bounds(&report, "frozen::q_dmap", "q_dmap").hi,
        q_from_str("1/2").unwrap()
    );

    let duplicate = library.replace(
        "accept q_dmap <= 9",
        "accept q_dmap <= 9\n    accept q_dmap <= 7",
    );
    let report = run(&duplicate, THEORY);
    assert!(report.findings.is_empty());
    assert!(
        report.diagnostics.iter().any(|diagnostic| {
            diagnostic.code == Code::DuplicateClause
                && diagnostic.message == "duplicate `accept q_dmap` policy"
        }),
        "{:?}",
        report.diagnostics
    );
}

#[test]
fn a_standard_quadrature_rule_costs_nothing_while_typed_rule_constants_are_priced() {
    // The integral of exp over [-1, 1] is e - 1/e = 2.3504.
    let library = "role r\nmeasurement integral_reading: r = 2.35 +- 0.01\nscope frozen {\n  limit price <= 2\n  check probe: integral_reading accept chi2 <= 4\n}";
    let rule = plumb::stdlib::EMBEDDED_STD
        .iter()
        .find(|(name, ..)| *name == "std.math.quadrature")
        .map(|(_, _, text)| *text)
        .unwrap();
    let prediction = "theory proposal { param s in [0.99, 1.01] predict r = s * sum(q in gauss_legendre_8, q[\"weight\"] * exp(q[\"node\"])) }";
    let standard = audit_with_modules(
        &[SourceFile::new(
            "proposal.plumb",
            format!("import std.math.quadrature\n{prediction}"),
        )],
        &BTreeMap::from([
            (
                "referee".into(),
                SourceFile::with_id(FileId(1), "referee.plumb", library),
            ),
            (
                "std.math.quadrature".into(),
                SourceFile::with_id(FileId(2), "std/math/quadrature.plumb", rule),
            ),
        ]),
        &MemoryStore::default(),
        "proposal",
        "frozen",
        None,
    );
    assert!(
        standard.diagnostics.is_empty(),
        "{:?}",
        standard.diagnostics
    );
    assert_eq!(
        standard.findings["frozen::probe"].disposition.class_key(),
        "compared"
    );
    let summary = standard.audit_summary.unwrap();
    assert_eq!(summary.complexity.numeric_literals, 0);
    assert_eq!(
        summary.study_admission.status,
        AdmissionStatus::WithinLimits
    );

    let typed = [
        ("0.960289856497536", "0.101228536290376"),
        ("0.796666477413627", "0.222381034453374"),
        ("0.525532409916329", "0.313706645877887"),
        ("0.183434642495650", "0.362683783378362"),
    ]
    .map(|(node, weight)| format!("{weight} * (exp(-{node}) + exp({node}))"))
    .join(" + ");
    let written = run(
        library,
        &format!("theory proposal {{ param s in [0.99, 1.01] predict r = s * ({typed}) }}"),
    );
    let summary = written.audit_summary.unwrap();
    assert!(summary.complexity.numeric_literals >= 8, "{summary:?}");
    assert_eq!(summary.study_admission.status, AdmissionStatus::Rejected);
    assert_eq!(summary.study_admission.limits[0].maximum, 2);

    // A candidate cannot declare its own copy of the table.
    let table = &rule[rule.find("table ").unwrap()..rule.find("\n\n--").unwrap()];
    let copied = run(library, &format!("{table}\n{prediction}"));
    assert!(
        copied
            .diagnostics
            .iter()
            .any(|d| d.code == Code::CandidateForbiddenItem),
        "{:?}",
        copied.diagnostics
    );
}

#[test]
fn conditioning_summary_and_goals_name_every_missing_premise_and_only_premises() {
    use plumb::domain::NextAction;
    let library = r#"
role signal
assumption regime.a: regime
assumption regime.b: regime
inference selected: signal = 6 +- 1 { conditioned on prior requires regime.a, regime.b }
scope frozen {
    allow regime.a, regime.b
    check probe: selected accept chi2 <= 1
}
"#;
    for (grants, expected) in [
        ("", vec!["regime.a", "regime.b"]),
        ("assume regime.a", vec!["regime.b"]),
        ("assume regime.a, regime.b", Vec::new()),
    ] {
        let report = run(
            library,
            &format!("theory proposal {{ {grants} predict signal = 6 }}"),
        );
        assert_eq!(
            status(&report),
            if expected.is_empty() {
                AuditStatus::Consistent
            } else {
                AuditStatus::Incomplete
            }
        );
        let summary = report.audit_summary.as_ref().unwrap();
        assert_eq!(summary.unsatisfied_conditioning, expected);
        if !expected.is_empty() {
            assert_eq!(summary.next_action, NextAction::CheckConditioning);
            assert!(
                report
                    .open_goals
                    .iter()
                    .any(|goal| goal.missing_premises == expected)
            );
        }
    }

    let mismatch = run(
        "role r\nmeasurement reading: r = 0 +- 1\nscope frozen { check endpoint: reading by exclusion_contour }",
        "theory proposal { predict r = 0 }",
    );
    assert_eq!(status(&mismatch), AuditStatus::Incomplete);
    let summary = mismatch.audit_summary.as_ref().unwrap();
    assert!(summary.unsatisfied_conditioning.is_empty());
    assert_eq!(summary.next_action, NextAction::ResolveBlocker);
    assert!(
        mismatch
            .open_goals
            .iter()
            .all(|goal| goal.missing_premises.is_empty())
    );
}

fn run_on_slice(
    study: &str,
    seed: Option<&BTreeMap<String, String>>,
    fixed: Option<&BTreeMap<String, String>>,
) -> Report {
    let report = plumb::check::audit_with_modules_and_fixed(
        &[SourceFile::new("proposal.plumb", "")],
        &BTreeMap::from([(
            "referee".into(),
            SourceFile::with_id(FileId(1), "referee.plumb", study),
        )]),
        &MemoryStore::default(),
        "model",
        "frozen",
        seed,
        fixed,
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    report
}

#[test]
fn passing_contours_retain_the_inherited_domain_of_the_candidate() {
    let study = r#"
role t
role s
assumption stat.source: statistical
inference endpt: t { noise published_interval(lower = 1, upper = 3, level = 0.9) assuming stat.source }
measurement b: s = 6 +- 1
theory common { param z in [-10,10] }
theory model extends common { predict t = 2 + z/20 }
theory control extends common { predict s = z }
compare extra: b ~ control accept chi2 <= 1 by consistency_graph
compare epi: endpt ~ model by exclusion_contour
scope frozen { check epi
  share witness with other }
scope other { check extra }
"#;
    let zero = BTreeMap::from([("z".to_owned(), "0".to_owned())]);
    for check in ["check epi", "check edge: endpt by exclusion_contour"] {
        let linked = study.replace("check epi", check);
        let local = linked.replace("share witness with other }\nscope other {", "");
        for variant in [linked, local] {
            let blocked = run_on_slice(&variant, None, Some(&zero));
            assert_eq!(
                blocked.audit_summary.unwrap().empirical,
                EmpiricalResult::Undetermined
            );
            let standalone =
                variant.replace("control extends common {", "control { param z in [-10,10]");
            assert_eq!(
                run_on_slice(&standalone, None, Some(&zero))
                    .audit_summary
                    .unwrap()
                    .empirical,
                EmpiricalResult::Agreement
            );
            for range in ["[0,6]", "[0,8]", "[6,6]"] {
                let pinned = variant
                    .replace("[-10,10]", range)
                    .replace("~ control accept", "~ control at z = 6 accept");
                assert_eq!(
                    run_on_slice(&pinned, None, None)
                        .audit_summary
                        .unwrap()
                        .empirical,
                    EmpiricalResult::Agreement
                );
            }
            for range in ["[0,1]", "[0,0]"] {
                let pinned = variant
                    .replace("[-10,10]", range)
                    .replace("~ control accept", "~ control at z = 6 accept");
                assert_eq!(
                    run_on_slice(&pinned, None, None)
                        .audit_summary
                        .unwrap()
                        .empirical,
                    EmpiricalResult::Undetermined
                );
            }
            assert_eq!(
                run_on_slice(&variant, Some(&zero), None)
                    .audit_summary
                    .unwrap()
                    .empirical,
                EmpiricalResult::Agreement
            );
        }
    }
}

#[test]
fn linked_contour_success_does_not_certify_an_entire_gaussian_box() {
    let study = r#"
role r
role t
measurement a: r = 6 +- 1
assumption stat.source: statistical
inference endpt: t { noise published_interval(lower = 1, upper = 3, level = 0.9) assuming stat.source }
theory model { param x in [-10,10] predict r = x predict t = x/20 + 2 }
compare probe: a ~ model accept chi2 <= 1 by consistency_graph
compare epi: endpt ~ model by exclusion_contour
scope frozen { check probe
 share witness with companion }
scope companion { check epi }
"#;
    let report = run_on_slice(study, None, None);
    assert_eq!(number(&report, "probe", "witness.x"), q_int(6));
    let shared = &report.findings["frozen::shared_witness"];
    assert_eq!(shared.disposition.class_key(), "compared");
    assert_eq!(shared.measures["joint.blocks"], "probe");
    assert_eq!(shared.measures["witness.x"], "6");
    assert_eq!(shared.measures["joint.endpoints"], "epi");
    assert_eq!(
        report.audit_summary.unwrap().empirical,
        EmpiricalResult::Agreement
    );
}

#[test]
fn proposed_witness_must_also_match_the_point_used_by_an_inherited_control() {
    let study = r#"
role r
role s
measurement a: r = 0 +- 1
measurement b: s = 6 +- 1
theory reference { param z in [0,8] predict r = z predict s = z }
theory model extends reference { param x in [0,8] override predict s = x }
compare ref: a ~ reference accept chi2 <= 1 by consistency_graph
scope frozen {
 check trial: b accept chi2 <= 1
 check ref
}
"#;
    let seed = |z: &str| BTreeMap::from([("x".into(), "6".into()), ("z".into(), z.into())]);
    let linked = study.replace(
        "check ref",
        "share witness with other }\nscope other { check ref",
    );
    for study in [study, linked.as_str()] {
        for (z, verified) in [("6", false), ("0", true)] {
            let report = run_on_slice(study, Some(&seed(z)), None);
            let summary = report.audit_summary.as_ref().unwrap();
            assert_eq!(summary.empirical, EmpiricalResult::Agreement);
            assert_eq!(summary.tested_domain.proposed_witness, Some(seed(z)));
            assert_eq!(number(&report, "ref", "witness.z"), q_int(0));
            assert_eq!(summary.tested_domain.witness_obligation.is_some(), verified);
            if let Some(shared) = report.findings.get("frozen::shared_witness") {
                assert_eq!(shared.measures.contains_key("witness.z"), verified);
            }
        }
        let detached = study
            .replace("model extends reference {", "model { param z in [0,8]")
            .replace("override predict s", "predict s");
        let report = run_on_slice(&detached, Some(&seed("6")), None);
        let domain = report.audit_summary.unwrap().tested_domain;
        assert!(domain.witness_obligation.is_some());
        let impossible = run_on_slice(study, None, Some(&seed("6")));
        assert_ne!(
            impossible.audit_summary.unwrap().empirical,
            EmpiricalResult::Agreement
        );
    }
}

#[test]
fn blocked_contours_do_not_erase_a_certified_likelihood_conflict_even_on_the_same_axis() {
    let study = r#"
role r
role s
role t
measurement a: r = 0 +- 1
measurement b: s = 6 +- 1
assumption stat.source: statistical
assumption regime.extra: regime
inference endpt: t {
 noise published_interval(lower = 1, upper = 3, level = 0.9) assuming stat.source
 GAP
}
theory model { param x in [-10,10] param z in [0,4] predict r = x predict s = x predict t = FORMULA }
compare epi: endpt ~ model by exclusion_contour
claim premise: 1 == 2 by exact_rational
scope frozen {
 check left: a accept chi2 <= 100
 check right: b accept chi2 <= 100
 accept q_dmap <= 10
 check CHECK
}
"#;
    for check in ["epi", "endpoint: endpt by exclusion_contour"] {
        for (condition, after) in [
            ("conditioned on extra requires regime.extra", ""),
            ("", " after premise"),
        ] {
            let prefix = if after.is_empty() {
                ""
            } else {
                "premise\n check "
            };
            let study = study
                .replace("CHECK", &format!("{prefix}{check}{after}"))
                .replace("GAP", condition);
            for expr in ["z", "z + (x-x)", "x"] {
                let report = run_on_slice(&study.replace("FORMULA", expr), None, None);
                let gate = &report.findings["frozen::q_dmap"];
                assert_eq!(gate.measures["q_dmap.result"], "conflict", "{expr}");
                assert_eq!(bounds(&report, "frozen::q_dmap", "q_dmap").lo, q_int(18));
                let summary = report.audit_summary.unwrap();
                assert_eq!(summary.empirical, EmpiricalResult::Conflict);
                assert_eq!(summary.coverage, plumb::domain::ScopeCoverage::Incomplete);
                assert!(summary.tested_domain.witness_obligation.is_none());
            }
        }
    }
}

#[test]
fn matching_inherited_fixes_use_the_control_witness_in_its_declared_units() {
    let study = r#"
role first: m
role second: m
measurement a: first = 0 +- 100 m
measurement b: second = 1000 +- 10 m
theory common { param z: km in [0 km,2 km] }
theory model extends common { predict first = z/20 }
theory control extends common { predict second = z }
compare extra: b ~ control accept chi2 <= 1 by consistency_graph
scope frozen { check trial: a accept chi2 <= 1
    check extra }
"#;
    let linked = study.replace(
        "check extra",
        "share witness with other } scope other { check extra",
    );
    for study in [study, linked.as_str()] {
        for fix in ["1 km", "1000 m"] {
            let at = BTreeMap::from([("z".to_owned(), fix.to_owned())]);
            let report = run_on_slice(study, None, Some(&at));
            assert_eq!(
                report.audit_summary.as_ref().unwrap().empirical,
                EmpiricalResult::Agreement,
                "{fix}"
            );
            assert_eq!(number(&report, "extra", "witness.z"), q_int(1));
        }
        let other = BTreeMap::from([("z".to_owned(), "1 m".to_owned())]);
        let report = run_on_slice(study, None, Some(&other));
        assert_eq!(
            report.audit_summary.unwrap().empirical,
            EmpiricalResult::Undetermined
        );
        let excluded = BTreeMap::from([("z".to_owned(), "1 km".to_owned())]);
        let conflict = run_on_slice(
            &study.replace("0 +- 100 m", "0 +- 1 m"),
            None,
            Some(&excluded),
        );
        assert_eq!(
            conflict.audit_summary.unwrap().empirical,
            EmpiricalResult::Conflict
        );
    }
}

#[test]
fn an_inherited_control_can_supply_a_verified_joint_point_without_changing_the_seed() {
    let study = r#"
role first
role second
measurement a: first = 0 +- 1
measurement b: second = 6 +- 1
theory common { param z in [-10,10] }
theory model extends common { predict first = z/20 }
theory control extends common { predict second = z }
compare extra: b ~ control accept chi2 <= 1 by consistency_graph
scope frozen { check trial: a accept chi2 <= 1
    check extra }
"#;
    let linked = study.replace(
        "check extra",
        "share witness with other } scope other { check extra",
    );
    let zero = BTreeMap::from([("z".to_owned(), "0".to_owned())]);
    for (study, gate) in [
        (study, "frozen::global_joint"),
        (linked.as_str(), "frozen::shared_witness"),
    ] {
        for seed in [Some(&zero), None] {
            let report = run_on_slice(study, seed, None);
            let summary = report.audit_summary.as_ref().unwrap();
            assert_eq!(summary.empirical, EmpiricalResult::Agreement);
            assert_eq!(summary.tested_domain.proposed_witness.as_ref(), seed);
            assert_eq!(
                summary.tested_domain.witness_obligation.as_deref(),
                Some(gate)
            );
            assert_eq!(number(&report, "extra", "witness.z"), q_int(6));
            assert_eq!(number(&report, "frozen::trial", "witness.z"), q_int(0));
            assert_eq!(number(&report, gate, "witness.z"), q_int(6));
            assert_eq!(q_canonical(&number(&report, gate, "chi2")), "9/100");
            assert_eq!(report.findings[gate].measures["joint.control"], "extra");
        }
        let fixed = run_on_slice(study, None, Some(&zero));
        assert_eq!(
            fixed.audit_summary.unwrap().empirical,
            EmpiricalResult::Undetermined
        );
        for incompatible in [
            study.replace("z/20", "z"),
            study.replace("predict first", "where z <= 1 predict first"),
            study
                .replace("extra: b", "extra: a")
                .replace("predict second = z", "predict first = z - 6"),
        ] {
            let report = run_on_slice(&incompatible, Some(&zero), None);
            let summary = report.audit_summary.unwrap();
            assert_ne!(summary.empirical, EmpiricalResult::Agreement);
            assert!(summary.tested_domain.witness_obligation.is_none());
        }
        let failed = run_on_slice(&study.replace("z/20", "z + 20"), Some(&zero), None);
        assert_eq!(
            failed.audit_summary.unwrap().empirical,
            EmpiricalResult::Conflict
        );
    }
}

#[test]
fn same_line_scope_policies_are_distinct_from_quantity_units() {
    for clause in [
        "share witness with companion",
        "limit price <= 2",
        "allow stat.shared",
        "baseline reference",
        "backend camb",
        "alpha 0.05",
        r#"note "whole scope""#,
        r#"note target "local check""#,
    ] {
        for cut in [
            "accept chi2 <= 1",
            "accept chi2 <= 4 when raw accept chi2 <= 3",
            "accept chi2 <= 5 accept abs(pull) <= 2",
        ] {
            let study = format!("scope test {{ check target: a {cut} {clause} }}");
            let parsed = parse(&SourceFile::new("inline.plumb", &study));
            assert!(
                parsed.diagnostics.is_empty(),
                "{study}: {:?}",
                parsed.diagnostics
            );
            let separated = parse(&SourceFile::new(
                "split.plumb",
                study.replace(clause, &format!("\n{clause}")),
            ));
            assert!(separated.diagnostics.is_empty());
            assert_eq!(dump(&parsed.module), dump(&separated.module));
        }
    }
    for source in [
        "def duration = 1 share",
        "scope test { check trial: a accept chi2 <= 1 share }",
    ] {
        let parsed = parse(&SourceFile::new("unit.plumb", source));
        assert!(
            parsed
                .diagnostics
                .iter()
                .any(|d| d.code == Code::UnknownUnit)
        );
    }
}

#[test]
fn a_common_witness_must_record_inherited_coordinates_used_only_by_the_control() {
    let study = r#"
role distance: km
role duration: s
measurement a: distance = 6000 +- 1000 m
measurement b: duration = 7 +- 1 s
theory family { param z in [0,8] s predict duration = z }
theory model extends family { param x in [0,8] km predict distance = x }
compare sky: a ~ model accept chi2 <= 0 by consistency_graph
compare clock: b ~ family accept chi2 <= 0 by consistency_graph
scope frozen { check sky LINK check clock }
"#;
    let seed = |z: &str| BTreeMap::from([("x".into(), "6 km".into()), ("z".into(), z.into())]);
    for link in ["", "share witness with companion } scope companion {"] {
        let linked = study.replace("LINK", link);
        let independent = linked.replace("extends family {", "{ param z in [0,8] s");
        for (src, common) in [(&linked, true), (&independent, false)] {
            for (proposed, valid) in [
                (None, false),
                (Some(seed("0 s")), false),
                (Some(seed("7 s")), true),
            ] {
                let report = run_on_slice(src, proposed.as_ref(), None);
                let summary = report.audit_summary.as_ref().unwrap();
                assert_eq!(summary.empirical, EmpiricalResult::Agreement);
                let pointer = &summary.tested_domain.witness_obligation;
                assert_eq!(pointer.is_some(), !common || valid);
                assert_eq!(number(&report, "clock", "witness.z"), q_int(7));
                if common && let Some(id) = pointer {
                    let fields = &report.findings[id].measures;
                    assert_eq!(fields["witness.z"], "7");
                    assert_eq!(fields["witness.z.unit"], "s");
                    assert_eq!(fields["witness.x"], "6");
                    assert_eq!(fields["witness.x.unit"], "km");
                }
            }
        }
    }
}
