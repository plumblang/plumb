mod tests {
    use plumb::check::audit::*;
    use plumb::check::{MemoryStore, audit_with_modules};
    use plumb::domain::{
        AuditStatus, ConflictKind, Disposition, EmpiricalResult, Outcome, RefusalReason,
        ScopeCoverage, SystematicsEvidence,
    };
    use plumb::syntax::diag::Code;
    use plumb::syntax::parser::{format, parse};
    use plumb::syntax::span::FileId;
    use plumb::syntax::span::SourceFile;
    use std::collections::BTreeMap;

    const CONTOUR_SCOPE: &str = r#"
role demo.shift: Dimensionless
assumption stat.published: StatisticalModel
assumption regime.fit: RegimeApproximation
inference contour: demo.shift {
  noise published_interval(lower = -1, upper = 1, level = 0.9) assuming stat.published
  conditioned on published_fit requires regime.fit
}
scope frozen {
  allow regime.fit
  check region: contour by exclusion_contour
}
"#;

    #[test]
    fn scope_contours_certify_the_admitted_box_without_a_gaussian_score() {
        let limit_scope = CONTOUR_SCOPE.replace(
            "noise published_interval(lower = -1, upper = 1, level = 0.9)",
            "value 1\n  noise published_limit(confidence = 0.9)",
        );
        for library in [CONTOUR_SCOPE, &limit_scope] {
            let library_file = SourceFile::with_id(FileId(1), "referee.plumb", library);
            let canonical = format(&parse(&library_file).module, &library_file);
            assert!(canonical.contains("check region: contour by exclusion_contour\n"));
            let libraries = BTreeMap::from([("referee".into(), library_file)]);
            for (bounds, grant, expected) in [
                ("in [0, 1]", "assume regime.fit", "compared"),
                ("in [2, 3]", "assume regime.fit", "conflict"),
                ("in [0, 2]", "assume regime.fit", "unresolved"),
                ("in [0, 1]", "", "blocked"),
                ("", "assume regime.fit", "blocked"),
            ] {
                let candidate = format!(
                    "theory proposal {{ param x {bounds}\n {grant}\n predict demo.shift = x }}"
                );
                let report = audit_with_modules(
                    &[SourceFile::new("candidate.plumb", &candidate)],
                    &libraries,
                    &MemoryStore::default(),
                    "proposal",
                    "frozen",
                    None,
                );
                assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
                let finding = &report.findings["frozen::region"];
                assert_eq!(finding.disposition.class_key(), expected, "{finding:?}");
                assert!(!finding.measures.contains_key("chi2"));
                let summary = report.audit_summary.unwrap();
                assert_eq!(
                    summary.empirical,
                    match expected {
                        "compared" => EmpiricalResult::Agreement,
                        "conflict" => EmpiricalResult::Conflict,
                        _ => EmpiricalResult::Undetermined,
                    }
                );
                assert_eq!(
                    summary.coverage == ScopeCoverage::Incomplete,
                    expected == "blocked"
                );
                assert!(summary.tested_domain.profiled.is_empty());
                assert_eq!(
                    summary.tested_domain.whole_box.contains_key("x"),
                    expected != "blocked"
                );
                assert!(summary.tested_domain.witness_obligation.is_none());
            }
        }
    }

    #[test]
    fn crossing_a_published_contour_does_not_certify_an_assignment() {
        let library = CONTOUR_SCOPE.replace(
            "noise published_interval",
            "bounded calibration: abs(delta) <= 1 along 1\n  noise published_interval",
        );
        let report = audit_endpoint_scope(
            &library,
            "theory proposal { assume regime.fit predict demo.shift = 1 }",
        );
        let summary = report.audit_summary.unwrap();
        assert_eq!(summary.coverage, ScopeCoverage::Complete);
        assert_eq!(summary.status, AuditStatus::SystematicsLimited);
        assert_eq!(summary.empirical, EmpiricalResult::Undetermined);
        assert_eq!(
            summary.uncertainty.systematics_limited["frozen::region"].evidence,
            SystematicsEvidence::CutoffCrossing
        );
        assert!(summary.tested_domain.witness_obligation.is_none());
    }

    #[test]
    fn scope_contour_without_accept_rejects_replacement_budgets() {
        let library = CONTOUR_SCOPE.replace(
            "check region: contour by exclusion_contour",
            "check region: contour by exclusion_contour when contour accept chi2 <= 4",
        );
        let parsed = parse(&SourceFile::with_id(FileId(1), "referee.plumb", &library));
        assert!(
            parsed
                .diagnostics
                .iter()
                .any(|d| d.code == Code::UnexpectedToken),
            "expected UnexpectedToken, got {:?}",
            parsed.diagnostics
        );
    }

    fn audit_endpoint_scope(library: &str, candidate: &str) -> plumb::check::Report {
        let report = audit_with_modules(
            &[SourceFile::new("candidate.plumb", candidate)],
            &BTreeMap::from([(
                "referee".into(),
                SourceFile::with_id(FileId(1), "referee.plumb", library),
            )]),
            &MemoryStore::default(),
            "proposal",
            "frozen",
            None,
        );
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        report
    }

    const ENDPOINT_SCOPE_DATA: &str = r#"
role test.first: Dimensionless
role test.second: Dimensionless
role test.signal: Dimensionless
measurement data_a: test.first = 0 +- 1
measurement data_b: test.second = 4 +- 1
measurement edge: test.signal {
  value 1
  noise published_limit(confidence = 0.95)
}
"#;

    #[test]
    fn evaluated_endpoints_leave_passing_audits_covered() {
        let gaussian_checks = [
            "check first: data_a accept chi2 <= 1",
            "check second: data_b accept chi2 <= 1",
        ];
        for count in 0..=gaussian_checks.len() {
            let gaussian = gaussian_checks[..count].join("\n");
            let report = audit_endpoint_scope(
                &format!(
                    "{ENDPOINT_SCOPE_DATA}\nscope frozen {{\ncheck endpoint: edge by exclusion_contour\n{gaussian}\n}}"
                ),
                "theory proposal { predict test.first = 0 predict test.second = 4 predict test.signal = 1 }",
            );
            let summary = report.audit_summary.unwrap();
            assert_eq!(summary.status, AuditStatus::Consistent, "{count}");
            assert!(summary.secondary_statuses.is_empty());
            assert_eq!(report.coverage.incomplete, Some(0));
            assert!(report.coverage.joint_excluded.is_empty());
            let endpoint = &report.findings["frozen::endpoint"];
            assert_eq!(endpoint.disposition.class_key(), "compared");
            let joint = &report.findings["frozen::global_joint"];
            assert_eq!(joint.measures["joint.endpoints"], "frozen::endpoint");
            assert!(!joint.measures.contains_key("joint.excluded"));
            if count == 2 {
                assert_eq!(joint.disposition.class_key(), "compared");
                assert_eq!(
                    joint.measures["joint.blocks"],
                    "frozen::first,frozen::second"
                );
            } else {
                assert_eq!(joint.disposition.class_key(), "conditional_result");
                assert!(!joint.measures.contains_key("joint.blocks"));
            }
        }
    }

    #[test]
    fn endpoint_scope_block_refuses_gaussian_data() {
        let report = audit_endpoint_scope(
            &format!(
                "{ENDPOINT_SCOPE_DATA}\nscope frozen {{ check endpoint: data_a by exclusion_contour }}"
            ),
            "theory proposal { predict test.first = 0 }",
        );
        assert_eq!(
            report.audit_summary.unwrap().status,
            AuditStatus::Incomplete
        );
        assert_eq!(report.coverage.incomplete, Some(1));
        assert!(report.coverage.joint_excluded.is_empty());
        assert!(matches!(
            &report.findings["frozen::endpoint"].disposition,
            Disposition::Blocked { reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(name), detail }
                if name == "data_a" && detail.contains("requires a published upper limit or scalar interval")
        ));
        assert!(!report.findings.contains_key("frozen::global_joint"));
    }

    #[test]
    fn endpoint_conflicts_are_evidence_alongside_gaussian_conflict_cores() {
        let scope = r#"
theory reference {
  param x in [0, 4]
  predict test.first = x
  predict test.second = x
  predict test.signal = 2
}
scope frozen {
  baseline reference
  check endpoint: edge by exclusion_contour
  check first: data_a accept chi2 <= 1
  check second: data_b accept chi2 <= 1
}
"#;
        let library = format!("{ENDPOINT_SCOPE_DATA}{scope}");
        let report = audit_endpoint_scope(
            &library,
            "theory proposal extends reference { override predict test.second = 4 }",
        );
        let summary = report.audit_summary.unwrap();
        assert_eq!(summary.status, AuditStatus::Contradicted);
        assert!(summary.secondary_statuses.is_empty());
        assert!(matches!(
            report.findings["frozen::endpoint"].disposition,
            Disposition::Evaluated {
                outcome: Outcome::Conflict {
                    kind: ConflictKind::DeclaredBudgetExceeded,
                    ..
                }
            }
        ));
        let joint = &report.findings["frozen::global_joint"];
        assert_eq!(joint.disposition.class_key(), "compared");
        assert_eq!(joint.measures["joint.endpoints"], "frozen::endpoint");
        assert!(report.coverage.joint_excluded.is_empty());

        let accommodated = audit_endpoint_scope(
            &library,
            r#"theory proposal extends reference {
  param step in [0, 4]
  override predict test.second = x + step
  override predict test.signal = 1
}"#,
        );
        let summary = accommodated.audit_summary.unwrap();
        assert_eq!(summary.status, AuditStatus::Accommodation, "{summary:?}");
        let evidence = summary.accommodation.unwrap();
        assert_eq!(evidence.parameters, ["step"]);
        assert_eq!(evidence.conflict_core, ["data_a", "data_b", "edge"]);
    }

    #[test]
    fn named_companion_obligations_use_only_their_declaring_scopes() {
        use plumb::evaluate::roles::{authority_scopes, has_authority};

        let library = r#"
assumption calibration.p: RegimeApproximation
claim primary_only: 1 == 1 by exact_rational
claim companion_only: 1 == 1 by exact_rational
claim common: 1 == 1 by exact_rational
scope frozen {
    allow calibration.p
    share witness with companion
    check primary_only
    check common
}
scope companion {
    check companion_only
    check common
}
"#;
        let entry = SourceFile::new("entry.plumb", "theory proposal { assume calibration.p }");
        let audit = Audit {
            theory: "proposal",
            scope: "frozen",
            witness: None,
            fixed: None,
            mode: AuditMode::Search,
        };
        for (allow, expected) in [
            ("", [true, false, false]),
            ("allow calibration.p", [true, true, true]),
        ] {
            let source =
                library.replace("scope companion {", &format!("scope companion {{ {allow}"));
            let modules = BTreeMap::from([(
                "referee".into(),
                SourceFile::with_id(FileId(1), "referee.plumb", &source),
            )]);
            let prepared = plumb::check::prepare(
                std::slice::from_ref(&entry),
                &modules,
                &MemoryStore::default(),
                Some(&audit),
            )
            .unwrap();
            let p = &prepared.program.resolved;
            let grant = &p.theories["proposal"].grants[0];
            for (name, permitted) in ["primary_only", "companion_only", "common"]
                .into_iter()
                .zip(expected)
            {
                assert_eq!(
                    has_authority(p, &authority_scopes(p, name), grant),
                    permitted,
                    "{name}"
                );
            }
        }
    }

    #[test]
    fn global_joint_checks_conditioning_with_each_blocks_own_role_plan() {
        let library = SourceFile::with_id(
            FileId(1),
            "referee.plumb",
            r#"
role test.a: Dimensionless
role test.b: Dimensionless
assumption regime.first: RegimeApproximation
inference data_a: test.a = 1 +- 1 { conditioned on compression requires regime.first }
measurement data_b: test.b = 1 +- 1
theory base {
 predict test.a = 1
 predict test.b = 1 assuming regime.first
}
scope frozen {
 check a: data_a accept chi2 <= 1
 check b: data_b accept chi2 <= 1
}"#,
        );
        let entry = SourceFile::new("entry.plumb", "theory proposal extends base {}");
        let libraries = BTreeMap::from([("referee".into(), library)]);
        for fixed_point in [false, true] {
            let audit = Audit {
                theory: "proposal",
                scope: "frozen",
                witness: None,
                fixed: None,
                mode: if fixed_point {
                    AuditMode::Parity
                } else {
                    AuditMode::Search
                },
            };
            let prepared = plumb::check::prepare(
                std::slice::from_ref(&entry),
                &libraries,
                &MemoryStore::default(),
                Some(&audit),
            )
            .unwrap();
            let program = &prepared.program;
            let blocks = ["frozen::a", "frozen::b"].map(|name| &program.resolved.compares[name]);
            let findings = blocks
                .iter()
                .map(|cmp| {
                    (
                        cmp.name.clone(),
                        plumb::evaluate::compare::evaluate_compare(program, cmp),
                    )
                })
                .collect();
            let (joint, _) = global_joint(
                program,
                "frozen::global_joint",
                &blocks,
                &findings,
                fixed_point,
                &plumb::evaluate::compare::ComparisonMemo::new(&Default::default()),
                &Default::default(),
            );
            assert!(
                matches!(joint.disposition, Disposition::Blocked {reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(ref req), ..} if req == "regime.first"),
                "{joint:?}"
            );
        }
    }

    #[test]
    fn only_observations_the_referee_reaches_can_supersede() {
        let base = r#"
assumption ontology.early : PhysicalOntology
role cosmo.rd : Dimensionless
role cosmo.theta : Dimensionless
inference rd_summary : cosmo.rd = 147 +- 1 {
  conditioned on early_fit requires ontology.early
}"#;
        let referee =
            "import std.base\nscope frozen {\n  check rd_block: rd_summary accept chi2 <= 4\n}";
        let deeper = "import std.base\nmeasurement theta : cosmo.theta = 1 +- 1 {\n  supersedes rd_summary when not ontology.early\n}";
        let run = |referee: &str, candidate: &str| {
            let report = audit_with_modules(
                &[SourceFile::new("candidate.plumb", candidate)],
                &BTreeMap::from([
                    (
                        "referee".into(),
                        SourceFile::with_id(FileId(1), "referee.plumb", referee),
                    ),
                    (
                        "std.base".into(),
                        SourceFile::with_id(FileId(2), "std/base.plumb", base),
                    ),
                    (
                        "std.deeper".into(),
                        SourceFile::with_id(FileId(3), "std/deeper.plumb", deeper),
                    ),
                ]),
                &MemoryStore::default(),
                "proposal",
                "frozen",
                None,
            );
            assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
            report.findings["frozen::rd_block"].clone()
        };
        let theory = "theory proposal {\n  param rd in [140, 155]\n  predict cosmo.rd = rd\n  predict cosmo.theta = rd / 147\n}";
        let ignored = run(referee, &format!("import std.deeper\n{theory}"));
        assert!(
            matches!(&ignored.disposition, Disposition::Blocked { reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(req), .. } if req == "ontology.early"),
            "{ignored:?}"
        );
        let reached = run(&format!("import std.deeper\n{referee}"), theory);
        assert_eq!(reached.disposition.class_key(), "compared", "{reached:?}");
        assert_eq!(
            reached.measures["supersession"],
            "rd_summary -> theta when not ontology.early"
        );
    }

    #[test]
    fn audit_records_the_selected_release_rows_and_objects_under_their_defining_names() {
        let library = r#"
role signal: Dimensionless
catalogue sky: "Shared catalogue"
release survey: "Published survey" objects sky
artifact mask: Axes from "rows" release survey
measurement sample: Vector[mask, Dimensionless] { value 0 noise gaussian(sigma = 1) }
"#;
        let referee =
            "import data (sample as subset)\nscope frozen { check block: subset accept chi2 <= 1 }";
        let axes = serde_json::json!({
            "schema_version": "plumb.axis_manifest/v1", "id": "selection",
            "items": [
                {"id": "visit-b", "role": "signal", "unit": "1", "coordinate": "", "object": "star"},
                {"id": "visit-a", "role": "signal", "unit": "1", "coordinate": "", "object": "star"}
            ]
        }).to_string().into_bytes();
        let mut store = MemoryStore::default();
        use sha2::{Digest, Sha256};
        store.insert_path("rows", format!("{:x}", Sha256::digest(&axes)), axes);
        let report = audit_with_modules(
            &[SourceFile::new(
                "entry.plumb",
                "import data (signal)\ntheory proposal { predict signal = 0 }",
            )],
            &BTreeMap::from([
                (
                    "data".into(),
                    SourceFile::with_id(FileId(1), "data.plumb", library),
                ),
                (
                    "referee".into(),
                    SourceFile::with_id(FileId(2), "referee.plumb", referee),
                ),
            ]),
            &store,
            "proposal",
            "frozen",
            None,
        );
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        let finding = &report.findings["frozen::block"];
        assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
        assert_eq!(finding.observed.len(), 1);
        let obs = &finding.observed[0];
        assert_eq!(obs.symbol, "data.sample");
        assert_eq!(
            serde_json::to_value(&obs.lineage).unwrap(),
            serde_json::json!({
                "origins": [], "tags": [], "releases": {"data.survey": ["visit-a", "visit-b"]},
                "objects": {"data.sky": ["star"]}
            })
        );
    }

    #[test]
    fn audit_requires_upstream_premises_for_the_resolved_reduction() {
        let library = r#"assumption regime.unscreened : RegimeApproximation
role native.omega : Dimensionless
role measured.gamma : Dimensionless
rule ppn : (native.omega) -> measured.gamma
  requires regime.unscreened
  = -1 / (2 + omega)
measurement solar : measured.gamma {
  value 0
  noise gaussian(sigma = 1)
}
scope referee {
  check solar_fit: solar accept chi2 <= 1
}
"#;
        let candidate = "theory proposal {\n  param omega : Dimensionless in [0, 1]\n  predict native.omega = omega\n}";
        let file = SourceFile::with_id(FileId(1), "referee.plumb", library);
        let canonical = format(&parse(&file).module, &file);
        let file = SourceFile::with_id(FileId(1), "referee.plumb", canonical.clone());
        assert_eq!(format(&parse(&file).module, &file), canonical);
        let run = |library: &str, candidate: &str| {
            let report = audit_with_modules(
                &[SourceFile::new("candidate.plumb", candidate)],
                &BTreeMap::from([(
                    "referee".into(),
                    SourceFile::with_id(FileId(1), "referee.plumb", library),
                )]),
                &MemoryStore::default(),
                "proposal",
                "referee",
                None,
            );
            assert!(
                report
                    .diagnostics
                    .iter()
                    .all(|d| d.severity != plumb::syntax::diag::Severity::Error),
                "{:?}",
                report.diagnostics
            );
            report
        };
        let family = format!(
            "{canonical}\ntheory trusted_base {{\n param omega: Dimensionless in [0, 2]\n assume regime.unscreened\n def gain = 1\n predict native.omega = gain * omega\n}}"
        );
        let child = "theory proposal extends trusted_base {\n override param omega: Dimensionless in [0, 1]\n predict extra.role = omega\n}";
        let family = format!("role extra.role: Dimensionless\n{family}");
        assert_eq!(
            run(&family, child).findings["referee::solar_fit"]
                .disposition
                .class_key(),
            "compared"
        );
        assert_eq!(
            run(&family.replace("value 0", "value 20"), child).findings["referee::solar_fit"]
                .disposition
                .class_key(),
            "conflict"
        );
        for changed in [
            "override def gain = 2",
            "override predict native.omega = omega",
        ] {
            let child = child.replace("predict extra.role = omega", changed);
            assert!(
                matches!(&run(&family, &child).findings["referee::solar_fit"].disposition,
                Disposition::Blocked { reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(req), .. } if req == "regime.unscreened")
            );
        }
        // Widening a trusted parameter box revokes inherited theory-wide grants.
        let widened = child.replace("in [0, 1]", "in [-100, 100]");
        assert!(
            matches!(&run(&family, &widened).findings["referee::solar_fit"].disposition,
            Disposition::Blocked { reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(req), .. } if req == "regime.unscreened")
        );
        // Overriding a role reached via a trusted rule revokes inherited theory-wide grants,
        // and a candidate bridge for a new role cannot borrow the ancestor's theory-wide grants.
        let conditioned_family = format!(
            "{family}\ninference solar_cond: measured.gamma = 0 +- 1 {{\n  conditioned on compression requires regime.unscreened\n}}\ninference extra_data: extra.role = 0 +- 1 {{\n  conditioned on extra_model requires regime.unscreened\n}}\nscope cond_referee {{\n  check cond_fit: solar_cond accept chi2 <= 4\n  check extra_fit: extra_data accept chi2 <= 4\n}}"
        );
        let run_cond = |cand: &str| {
            audit_with_modules(
                &[SourceFile::new("candidate.plumb", cand)],
                &BTreeMap::from([(
                    "referee".into(),
                    SourceFile::with_id(FileId(1), "referee.plumb", &conditioned_family),
                )]),
                &MemoryStore::default(),
                "proposal",
                "cond_referee",
                None,
            )
        };
        let baseline = run_cond(child);
        assert_eq!(
            baseline.findings["cond_referee::cond_fit"]
                .disposition
                .class_key(),
            "compared"
        );
        assert!(
            matches!(&baseline.findings["cond_referee::extra_fit"].disposition,
            Disposition::Blocked { reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(req), .. } if req == "regime.unscreened"),
            "{:?}",
            baseline.findings["cond_referee::extra_fit"].disposition
        );
        let bypass_rule =
            run_cond("theory proposal extends trusted_base {\n  predict measured.gamma = 0\n}");
        assert!(
            matches!(&bypass_rule.findings["cond_referee::cond_fit"].disposition,
            Disposition::Blocked { reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(req), .. } if req == "regime.unscreened"),
            "{:?}",
            bypass_rule.findings["cond_referee::cond_fit"].disposition
        );
        let blocked = run(&canonical, candidate);
        let finding = &blocked.findings["referee::solar_fit"];
        assert!(matches!(&finding.disposition, Disposition::Blocked {
            reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(missing), ..
        } if missing == "regime.unscreened"));
        assert_eq!(
            finding.bridge_id.as_deref(),
            Some("ppn(proposal.native.omega)")
        );
        assert!(finding.assumptions.contains("regime.unscreened"));
        let unrestricted = run(
            &canonical.replace("  requires regime.unscreened\n", ""),
            candidate,
        );
        assert_ne!(blocked.ir_sha256, unrestricted.ir_sha256);
        for who in [
            candidate.replace(
                "  predict native.omega",
                "  assume regime.unscreened\n  predict native.omega",
            ),
            candidate.replace(
                "predict native.omega = omega",
                "predict native.omega = omega assuming regime.unscreened",
            ),
        ] {
            let report = run(&canonical, &who);
            assert!(matches!(&report.findings["referee::solar_fit"].disposition,
                Disposition::Blocked { reason: RefusalReason::IncompatibleConditioning, blocked_by: Some(req), detail }
                if req == "regime.unscreened" && detail.contains("the scope's `allow` policy does not list")));
        }
    }
}

mod backend_point_tests {
    use plumb::check::MemoryStore;
    use plumb::check::audit::*;
    use plumb::domain::Disposition;
    use plumb::domain::Finding;
    use plumb::domain::UnresolvedReason;
    use plumb::domain::{Outcome, RefusalReason};
    use plumb::syntax::span::FileId;
    use plumb::syntax::span::SourceFile;
    use std::collections::BTreeMap;

    fn backend_point(library: &str, source: &str) -> plumb::check::Report {
        let library = SourceFile::with_id(FileId(1), "lab.plumb", library);
        let modules = BTreeMap::from([("lab".into(), library)]);
        let audit = Audit {
            theory: "point",
            scope: "laboratory",
            witness: None,
            fixed: None,
            mode: AuditMode::BackendPoint,
        };
        let source = SourceFile::new("point.plumb", source);
        let prepared =
            plumb::check::prepare(&[source], &modules, &MemoryStore::default(), Some(&audit))
                .unwrap();
        plumb::check::check_with_lean_evidence(&prepared, &Default::default(), Some(&audit))
    }

    fn needs_common_point(finding: &Finding) {
        assert!(
            matches!(&finding.disposition, Disposition::Evaluated {
            outcome: Outcome::Unresolved { reason: UnresolvedReason::BoundTooLoose, detail }
        } if detail.contains("cannot certify a common point")),
            "{finding:#?}"
        );
    }

    #[test]
    fn backend_named_cuts_need_a_common_point_with_a_shared_nuisance() {
        let library = r#"
role sample.left
role sample.right
nuisance calibration : Dimensionless ~ gaussian(sigma = 1)
measurement left : sample.left = 0 +- 1 { shared calibration along ones }
measurement right : sample.right = 0 +- 1 { shared calibration along ones }
scope laboratory {
  backend solver
  check pair: left, right accept chi2 <= 1, left.chi2 <= 1
}"#;
        let source = "theory point { predict sample.left = 0 predict sample.right = 0 }";
        let report = backend_point(library, source);
        needs_common_point(&report.findings["laboratory::pair"]);

        let independent = library.replace(" { shared calibration along ones }", "");
        let report = backend_point(&independent, source);
        assert_eq!(
            report.findings["laboratory::pair"].disposition.class_key(),
            "compared"
        );
    }

    #[test]
    fn backend_named_cuts_can_each_be_limited_by_the_same_bounded_offset() {
        let library = r#"
role sample.left
role sample.right
bounded offset : abs(delta) <= 2
measurement left : sample.left = 2 +- 1 { shared offset along ones }
measurement right : sample.right = -2 +- 1 { shared offset along ones }
scope laboratory {
  backend solver
  check pair: left, right accept chi2 <= 20, left.chi2 <= 1, right.chi2 <= 1
  check left_only: left accept chi2 <= 1
  check right_only: right accept chi2 <= 1
}"#;
        let source = "theory point { predict sample.left = 0 predict sample.right = 0 }";
        let report = backend_point(library, source);
        for id in ["laboratory::left_only", "laboratory::right_only"] {
            let finding = &report.findings[id];
            assert!(
                matches!(&finding.disposition, Disposition::Evaluated {
                outcome: Outcome::SystematicsLimited { limited_by, .. }
            } if limited_by == &["offset"]),
                "{finding:#?}"
            );
        }
        needs_common_point(&report.findings["laboratory::pair"]);

        let single = library.replace(
            "check pair: left, right accept chi2 <= 20, left.chi2 <= 1, right.chi2 <= 1",
            "check pair: left accept chi2 <= 1, left.chi2 <= 2",
        );
        let report = backend_point(&single, source);
        needs_common_point(&report.findings["laboratory::pair"]);
    }

    #[test]
    fn numerical_discrepancy_is_not_a_parameter_to_fit() {
        let library = SourceFile::with_id(
            FileId(1),
            "lab.plumb",
            r#"
assumption regime.compressed : RegimeApproximation
role sample.summary : Dimensionless
role sample.direct : Dimensionless
inference summary : sample.summary = 1 +- 1 {
  conditioned on fit_model requires regime.compressed
}
measurement direct : sample.direct = 10 +- 1 {
  supersedes summary when not regime.compressed
}
scope laboratory {
  backend solver
  check probe: summary accept chi2 <= 4
}"#,
        );
        let modules = BTreeMap::from([("lab".into(), library)]);
        let audit = Audit {
            theory: "point",
            scope: "laboratory",
            witness: None,
            fixed: None,
            mode: AuditMode::BackendPoint,
        };
        for (range, outcome) in [
            ("[9,11]", "compared"),
            ("[1,2]", "conflict"),
            ("[1,11]", "unresolved"),
        ] {
            let file = SourceFile::new(
                "point.plumb",
                format!(
                    "theory point {{ param r in {range}\n predict sample.direct = r\n predict sample.summary = 1 }}"
                ),
            );
            let prepared =
                plumb::check::prepare(&[file], &modules, &MemoryStore::default(), Some(&audit))
                    .unwrap();
            let report = plumb::check::check_with_lean_evidence(
                &prepared,
                &Default::default(),
                Some(&audit),
            );
            let finding = &report.findings["laboratory::probe"];
            assert_eq!(finding.disposition.class_key(), outcome, "{finding:?}");
            assert!(finding.measures.contains_key("supersession"));
            assert!(report.audit_summary.is_none());
        }

        let library = &modules["lab"].text;
        let source = "theory point { param r in [1,11]\n predict sample.direct = r }";
        for (observed, supersession) in [
            ("direct", None),
            (
                "summary",
                Some("summary -> direct when not regime.compressed"),
            ),
        ] {
            let library =
                library.replace("check probe: summary", &format!("check probe: {observed}"));
            let report = backend_point(&library, source);
            let finding = &report.findings["laboratory::probe"];
            assert!(
                matches!(
                    finding.disposition,
                    Disposition::Evaluated {
                        outcome: Outcome::Unresolved {
                            reason: UnresolvedReason::BoundTooLoose,
                            ..
                        }
                    }
                ),
                "{finding:#?}"
            );
            assert_eq!(
                finding
                    .measures
                    .get("supersession")
                    .and_then(|v| v.as_str()),
                supersession
            );
        }

        let mut ambiguous = modules.clone();
        let src = ambiguous.get_mut("lab").unwrap();
        src.text.push_str("\nmeasurement other : sample.direct = 10 +- 1 {\n supersedes summary when not regime.compressed\n}");
        let file = SourceFile::new(
            "point.plumb",
            "theory point { param r in [9,11]\n predict sample.direct = r\n predict sample.summary = 1 }",
        );
        let prepared =
            plumb::check::prepare(&[file], &ambiguous, &MemoryStore::default(), Some(&audit))
                .unwrap();
        let report =
            plumb::check::check_with_lean_evidence(&prepared, &Default::default(), Some(&audit));
        assert!(matches!(
            report.findings["laboratory::probe"].disposition,
            Disposition::Blocked {
                reason: RefusalReason::IncompatibleConditioning,
                ..
            }
        ));
    }

    #[test]
    fn backend_groups_require_complete_budgets_and_keep_named_cuts() {
        let library = r#"
assumption regime.compressed : RegimeApproximation
role sample.summary
role sample.direct
role sample.retained
inference summary : sample.summary = 1 +- 1 {
  conditioned on fit_model requires regime.compressed
}
measurement direct : sample.direct = 10 +- 1 {
  supersedes summary when not regime.compressed
}
measurement retained : sample.retained = 0 +- 1
scope laboratory {
  backend solver
  check probe: summary, retained accept chi2 <= 9, retained.chi2 RETAINED_CUT
  REPLACEMENT
}"#;
        let audit = Audit {
            theory: "point",
            scope: "laboratory",
            witness: None,
            fixed: None,
            mode: AuditMode::BackendPoint,
        };
        for (budget, retained, expected) in [
            ("", "<= 1", "supply a replacement budget"),
            (
                "when direct accept chi2 <= 2",
                "<= 1",
                "complete routed block",
            ),
            ("when direct, retained accept chi2 <= 2", "<= 1", "compared"),
            ("when direct, retained accept chi2 < 2", "<= 1", "conflict"),
            ("when direct, retained accept chi2 <= 2", "< 1", "conflict"),
        ] {
            let modules = BTreeMap::from([(
                "lab".into(),
                SourceFile::with_id(
                    FileId(1),
                    "lab.plumb",
                    library
                        .replace("REPLACEMENT", budget)
                        .replace("RETAINED_CUT", retained),
                ),
            )]);
            let source = SourceFile::new(
                "point.plumb",
                "theory point { param r in [9,9]\n predict sample.direct = r\n predict sample.retained = 1\n predict sample.summary = 1 }",
            );
            let prepared =
                plumb::check::prepare(&[source], &modules, &MemoryStore::default(), Some(&audit))
                    .unwrap();
            let report = plumb::check::check_with_lean_evidence(
                &prepared,
                &Default::default(),
                Some(&audit),
            );
            let finding = &report.findings["laboratory::probe"];
            if let Disposition::Blocked { reason, detail, .. } = &finding.disposition {
                assert_eq!(*reason, RefusalReason::IncompatibleConditioning);
                assert!(detail.contains(expected), "{finding:?}");
            } else {
                assert_eq!(finding.disposition.class_key(), expected, "{finding:?}");
            }
        }
    }
}
