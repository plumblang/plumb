mod tests {
    use plumb::domain::ComparisonVerdict;
    use plumb::domain::Disposition;
    use plumb::domain::Finding;
    use plumb::domain::Outcome;
    use plumb::domain::Receipt;
    use plumb::domain::{
        AssumptionLedger, AttemptEnvelope, AuditStatus, AuditSummary, ComparisonRecord,
        CoverageMatrix, ExecutionState, NextAction, PremiseAdmissibility, RefusalReason,
    };
    use plumb::domain::{AuditBody, IntervalBound, Measure};
    use plumb::report::*;
    use std::collections::BTreeMap;

    fn compared(
        obligation_id: &str,
        metric: &str,
        value: impl Into<Measure>,
        unit: &str,
    ) -> Finding {
        Finding {
            obligation_id: obligation_id.to_string(),
            observed: Vec::new(),
            comparison_inputs: None,
            execution: ExecutionState::Completed,
            premise_admissibility: PremiseAdmissibility::Unchecked,
            disposition: Disposition::Evaluated {
                outcome: Outcome::Compared {
                    record: ComparisonRecord {
                        metric: metric.to_string(),
                        conditioning: String::new(),
                        observation_sha256: String::new(),
                        prediction_sha256: String::new(),
                        covariance_sha256: None,
                        axis_sha256: String::new(),
                        value: value.into(),
                        unit: unit.to_string(),
                    },
                },
            },
            assumptions: AssumptionLedger::default(),
            active_biases: Vec::new(),
            checker_id: None,
            bridge_id: None,
            measures: BTreeMap::new(),
            assumption_hitting_sets: None,
        }
    }

    #[test]
    fn dimensionless_unit_is_not_concatenated_onto_value() {
        let line = format_finding_line(&compared("fit", "chi2", "1/2", "1"));
        assert!(line.contains("COMPARED(chi2=1/2)"), "{line}");
        assert!(!line.contains("1/21"), "{line}");

        let dim_line = format_finding_line(&compared("fit", "delta", "3", "mag"));
        assert!(dim_line.contains("COMPARED(delta=3 mag)"), "{dim_line}");
    }

    #[test]
    fn compare_verdicts_render_cleanly() {
        let out = render_compare_verdicts(&[
            ComparisonVerdict::Comparable {
                obligation_id: "c1".to_string(),
                metric: "chi2".to_string(),
                left_value: "1/40".into(),
                right_value: "13/180".into(),
                same_body_digest: false,
            },
            ComparisonVerdict::Refused {
                obligation_id: "c2".to_string(),
                reason: RefusalReason::AxisMismatch,
                detail: "Axis manifest digests differ between receipts.".to_string(),
            },
        ]);
        assert!(out.contains("COMPARABLE(comparable): chi2 left=1/40 right=13/180"));
        assert!(out.contains("REFUSED(AxisMismatch): Axis manifest digests differ"));
    }

    #[test]
    fn compared_values_never_fuse_with_their_units() {
        let findings = vec![
            compared("dimensionless", "chi2", "25/41", "1"),
            compared("unitless", "chi2", "25/41", ""),
            compared("rate", "chi2", "70", "km/s/Mpc"),
        ];
        let body = AuditBody {
            artifact_provenance: Default::default(),
            backend_point: None,
            axiom_summary: Default::default(),
            audit_summary: None,
            open_goals: Vec::new(),
            schema_version: "plumb.audit_body/v1".to_string(),
            ir_sha256: "0123456789abcdef".to_string(),
            scope_id: None,
            scope_notes: BTreeMap::new(),
            coverage: CoverageMatrix::from_findings(&findings),
            findings: findings
                .into_iter()
                .map(|f| (f.obligation_id.clone(), f))
                .collect(),
            expectations: BTreeMap::new(),
            emitted: BTreeMap::new(),
        };
        let summary = render_terminal_summary(&body);
        assert!(summary.contains("COMPARED(chi2=25/41) "), "{summary}");
        assert!(!summary.contains("25/411"), "{summary}");
        assert!(summary.contains("COMPARED(chi2=70 km/s/Mpc)"), "{summary}");
    }

    fn example_receipt() -> Receipt {
        let excluded = compared("frozen::overlap", "chi2", "0", "1");
        let mut coverage = CoverageMatrix::from_findings(std::slice::from_ref(&excluded));
        coverage.joint_excluded.push(excluded.obligation_id.clone());
        Receipt {
            schema_version: "plumb.receipt/v1".into(),
            envelope: AttemptEnvelope {
                workspace_lock_sha256: None,
                audit: None,
                build_id: String::new(),
                compiler_sha256: String::new(),
                certificate_memo_hits: Vec::new(),
                attempt_id: String::new(),
                predecessor_attempt_id: None,
                timestamp_utc: String::new(),
                plumb_version: String::new(),
                target: "proposal.plumb".into(),
                std_lock_sha256: String::new(),
                inputs_sha256: String::new(),
                ir_sha256: String::new(),
                body_sha256: String::new(),
                execution: ExecutionState::Completed,
            },
            body: AuditBody {
                artifact_provenance: Default::default(),
                backend_point: None,
                axiom_summary: Default::default(),
                open_goals: Vec::new(),
                audit_summary: Some(AuditSummary {
                    experiment: None,
                    status: AuditStatus::Incomplete,
                    secondary_statuses: Vec::new(),
                    next_action: NextAction::ResolveOverlap,
                    complexity: Default::default(),
                    study_admission: plumb::domain::StudyAdmission::assess(Vec::new()),
                    unused_parameters: Vec::new(),
                    unsatisfied_conditioning: Vec::new(),
                    empirical: plumb::domain::EmpiricalResult::Undetermined,
                    coverage: plumb::domain::ScopeCoverage::Incomplete,
                    tested_domain: plumb::domain::TestedDomain {
                        theory: "proposal".into(),
                        kind: plumb::domain::DomainKind::FixedPoint,
                        fixed: BTreeMap::new(),
                        singletons: BTreeMap::new(),
                        profiled: BTreeMap::new(),
                        whole_box: BTreeMap::new(),
                        unprobed: Vec::new(),
                        constraints: Vec::new(),
                        proposed_witness: None,
                        witness_obligation: None,
                    },
                    uncertainty: Default::default(),
                    non_identifiable: BTreeMap::new(),
                    conflicts: Vec::new(),
                    predictive_surplus: plumb::domain::PredictiveSurplus {
                        status: plumb::domain::SurplusStatus::NotAssessed,
                        baselines: BTreeMap::new(),
                    },
                    accommodation: None,
                }),
                schema_version: "plumb.audit_body/v1".into(),
                ir_sha256: String::new(),
                scope_id: Some("frozen".into()),
                scope_notes: BTreeMap::new(),
                coverage,
                findings: BTreeMap::from([(excluded.obligation_id.clone(), excluded)]),
                expectations: BTreeMap::new(),
                emitted: BTreeMap::new(),
            },
        }
    }

    #[test]
    fn markdown_keeps_scalar_backend_values_and_splits_distinct_multipole_ranges() {
        use plumb::domain::verdict::{BackendPoint, BackendQuantity, BackendTier, BackendTrust};

        let mut receipt = example_receipt();
        let mut quantities = BTreeMap::new();
        for (binding, output, error, rounding) in [
            ("rd", "drag_horizon", "1/100", "1/200"),
            ("tt[9]", "lensed_tt[9]", "1/100", "1/8"),
            ("tt[10]", "lensed_tt[10]", "1/100", "1/12"),
            ("tt[12]", "lensed_tt[12]", "1/100", "1/10"),
            ("tt[13]", "lensed_tt[13]", "1/200", "1/10"),
            ("tt[14]", "lensed_tt[14]", "1/200", "1/20"),
            ("tt[15]", "lensed_tt[16]", "1/200", "1/20"),
        ] {
            quantities.insert(
                binding.into(),
                BackendQuantity {
                    quantity: format!("camb.{output}"),
                    unit: if binding == "rd" {
                        "Mpc"
                    } else {
                        "Dimensionless"
                    }
                    .into(),
                    value: "123".into(),
                    declared_error: error.into(),
                    print_error: rounding.into(),
                },
            );
        }
        receipt.body.backend_point = Some(BackendPoint {
            backend: "camb".into(),
            adapter_source_revision: String::new(),
            version: "1.6.5".into(),
            tier: BackendTier::T3,
            trust: BackendTrust::BackendEvaluated,
            theory: "example".into(),
            executable_sha256: String::new(),
            data_sha256: BTreeMap::new(),
            request_sha256: String::new(),
            configuration: String::new(),
            quantities,
        });
        let markdown = render_markdown(&receipt);
        assert!(markdown.contains("`rd` (camb.drag_horizon): 123 Mpc"));
        assert!(markdown.contains("`tt[9…10]` (`camb.lensed_tt`, 2 multipoles) with declared discrepancy 1/100 and maximum print rounding 1/8 Dimensionless"));
        assert!(markdown.contains("`tt[12]` (camb.lensed_tt[12]): 123"));
        assert!(markdown.contains("`tt[13…14]` (`camb.lensed_tt`, 2 multipoles) with declared discrepancy 1/200 and maximum print rounding 1/10 Dimensionless"));
        assert!(markdown.contains("`tt[15]` (camb.lensed_tt[16]): 123"));
        assert_eq!(markdown.matches("`receipt.json`").count(), 1);
    }

    #[test]
    fn markdown_places_joint_exclusions_outside_the_disposition_table() {
        let mut receipt = example_receipt();
        let table = "## Coverage\n\n| Class | Count |\n| --- | ---: |\n| total_obligations | 1 |\n| `compared` | 1 |\n";
        let note = "- Joint Excluded (1): `frozen::overlap`\n";
        let axioms = "## Assumptions\n\n| Group | Count |\n| --- | ---: |\n| `discharged` | 0 |\n| `postulates` | 0 |\n| `empirical_floor` | 0 |\n| `open_premises` | 0 |\n| `tested_domain` | 0 |\n";

        let markdown = render_markdown(&receipt);
        let (_, summary) = markdown.split_once("## Audit Summary\n").unwrap();
        assert!(summary.contains(&format!("{note}\n{table}\n{axioms}\n## Findings\n")));
        assert_eq!(markdown.matches(note).count(), 1);

        receipt.body.audit_summary = None;
        let markdown = render_markdown(&receipt);
        assert!(markdown.contains(&format!("{table}\n{note}\n{axioms}\n## Findings\n")));
        assert_eq!(markdown.matches(note).count(), 1);
    }

    #[test]
    fn audit_parameter_bounds_keep_exact_values_and_preview_large_fractions() {
        let mut fit = compared("fit", "chi2", "1", "1");
        fit.measures.extend([
            (
                "param.x".into(),
                IntervalBound {
                    lo: "1/1000000000".into(),
                    hi: "2".into(),
                }
                .into(),
            ),
            ("param.x.unit".into(), "m".into()),
            (
                "param.y".into(),
                IntervalBound {
                    lo: "-1/2".into(),
                    hi: "1/2".into(),
                }
                .into(),
            ),
        ]);
        let body = AuditBody {
            artifact_provenance: Default::default(),
            backend_point: None,
            axiom_summary: Default::default(),
            audit_summary: None,
            open_goals: Vec::new(),
            schema_version: "plumb.audit_body/v1".into(),
            ir_sha256: String::new(),
            scope_id: Some("frozen".into()),
            scope_notes: BTreeMap::new(),
            coverage: CoverageMatrix::from_findings(std::slice::from_ref(&fit)),
            findings: BTreeMap::from([("fit".into(), fit)]),
            expectations: BTreeMap::new(),
            emitted: BTreeMap::new(),
        };
        let summary = render_terminal_summary(&body);
        assert!(
            summary.contains("param.x: 1/1000000000 .. 2 m (~1.0000e-9 .. 2)\n"),
            "{summary}"
        );
        assert!(summary.contains("param.y: -1/2 .. 1/2\n"), "{summary}");
    }

    #[test]
    fn big_rational_intervals_and_open_phenomena_render_cleanly() {
        let big = compared(
            "quad",
            "chi2",
            IntervalBound {
                lo: "264111053180329329/18446744073709551616".into(),
                hi: "66027763316214531/4611686018427387904".into(),
            },
            "1",
        );
        let line = format_finding_line(&big);
        assert!(line.contains("(~[0.014317, 0.014317])"), "{line}");

        let mut open_measures = BTreeMap::new();
        open_measures.insert(
            "phenomenon".to_string(),
            "Cluster lensing remains open.".into(),
        );
        let open = Finding {
            obligation_id: "cluster_lensing".to_string(),
            observed: Vec::new(),
            comparison_inputs: None,
            execution: ExecutionState::NotRun,
            premise_admissibility: PremiseAdmissibility::Unchecked,
            disposition: Disposition::Unassessed {
                reason: plumb::domain::UnassessedReason::OpenObligation,
            },
            assumptions: AssumptionLedger::default(),
            active_biases: Vec::new(),
            checker_id: None,
            bridge_id: None,
            measures: open_measures,
            assumption_hitting_sets: None,
        };
        let open_line = format_finding_line(&open);
        assert!(
            open_line.contains("UNASSESSED(OpenObligation): Cluster lensing remains open."),
            "{open_line}"
        );
    }
}
