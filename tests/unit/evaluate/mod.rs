mod claims;
mod compare;
mod graph;
mod lean;
mod linalg;
mod num;
mod taylor;

mod tests {
    use plumb::domain::ComparisonVerdict;
    use plumb::domain::Disposition;
    use plumb::domain::EvidenceMethod;
    use plumb::domain::Outcome;
    use plumb::domain::Receipt;
    use plumb::domain::RefusalReason;
    use plumb::domain::{
        AssumptionLedger, AttemptEnvelope, AuditBody, ComparisonRecord, CoverageMatrix,
        ExecutionState, Finding, PremiseAdmissibility,
    };
    use plumb::evaluate::*;
    use std::collections::BTreeMap;
    use std::collections::BTreeSet;

    fn compared_finding(
        oid: &str,
        record: ComparisonRecord,
        active_biases: Vec<String>,
    ) -> Finding {
        Finding {
            obligation_id: oid.to_string(),
            observed: Vec::new(),
            comparison_inputs: Some(plumb::domain::ComparisonInputs {
                units: vec!["1".into()],
                rows_sha256: "a".repeat(64),
                data_sha256: "b".repeat(64),
                uncertainty_sha256: "c".repeat(64),
                conditions_sha256: "d".repeat(64),
            }),
            execution: ExecutionState::Completed,
            premise_admissibility: PremiseAdmissibility::Unchecked,
            disposition: Disposition::Evaluated {
                outcome: Outcome::Compared { record },
            },
            assumptions: AssumptionLedger::default(),
            active_biases,
            checker_id: Some("gaussian_ldlt".to_string()),
            bridge_id: Some("b".to_string()),
            measures: BTreeMap::new(),
            assumption_hitting_sets: None,
        }
    }

    fn base_record() -> ComparisonRecord {
        ComparisonRecord {
            metric: "chi2".to_string(),
            conditioning: "cond_a".to_string(),
            observation_sha256: "obs_sha_1".to_string(),
            prediction_sha256: "pred_sha_left".to_string(),
            covariance_sha256: Some("cov_sha_1".to_string()),
            axis_sha256: "axis_sha_1".to_string(),
            value: "5/4".into(),
            unit: "Dimensionless".to_string(),
        }
    }

    fn receipt_with(body_sha256: &str, findings: Vec<Finding>) -> Receipt {
        let coverage = CoverageMatrix::from_findings(&findings);
        let map = findings
            .into_iter()
            .map(|f| (f.obligation_id.clone(), f))
            .collect();
        Receipt {
            schema_version: "plumb.receipt/v1".to_string(),
            envelope: AttemptEnvelope {
                workspace_lock_sha256: None,
                audit: None,
                build_id: String::new(),
                compiler_sha256: String::new(),
                certificate_memo_hits: Vec::new(),
                attempt_id: "attempt-1".to_string(),
                predecessor_attempt_id: None,
                timestamp_utc: "unix:0".to_string(),
                plumb_version: "0.0.0".to_string(),
                target: "demo.plumb".to_string(),
                std_lock_sha256: "std_sha".to_string(),
                inputs_sha256: "in_sha".to_string(),
                ir_sha256: "ir_sha".to_string(),
                body_sha256: body_sha256.to_string(),
                execution: ExecutionState::Completed,
            },
            body: AuditBody {
                artifact_provenance: Default::default(),
                backend_point: None,
                axiom_summary: Default::default(),
                audit_summary: None,
                open_goals: Vec::new(),
                schema_version: "plumb.audit_body/v1".to_string(),
                ir_sha256: "ir_sha".to_string(),
                scope_id: None,
                scope_notes: BTreeMap::new(),
                coverage,
                findings: map,
                expectations: BTreeMap::new(),
                emitted: BTreeMap::new(),
            },
        }
    }

    #[test]
    fn compare_receipts_accepts_different_predictions_on_identical_data() {
        let left = receipt_with(
            "body_a",
            vec![compared_finding(
                "c1",
                base_record(),
                vec!["obs.noise".into()],
            )],
        );
        let mut right_rec = base_record();
        right_rec.prediction_sha256 = "pred_sha_right".to_string();
        right_rec.value = "5/2".into();
        let right = receipt_with(
            "body_b",
            vec![compared_finding("c1", right_rec, vec!["obs.noise".into()])],
        );
        assert_eq!(
            compare_receipts(&left, &right),
            vec![ComparisonVerdict::Comparable {
                obligation_id: "c1".to_string(),
                metric: "chi2".to_string(),
                left_value: "5/4".into(),
                right_value: "5/2".into(),
                same_body_digest: false,
            }]
        );
    }

    #[test]
    fn compare_receipts_requires_empirical_inputs_on_both_sides() {
        let mut f = compared_finding("c1", base_record(), vec![]);
        let complete = receipt_with("first", vec![f.clone()]);
        f.comparison_inputs = None;
        let absent = receipt_with("second", vec![f]);
        for (a, b) in [
            (&complete, &absent),
            (&absent, &complete),
            (&absent, &absent),
        ] {
            assert!(matches!(
                compare_receipts(a, b).as_slice(),
                [ComparisonVerdict::Refused {
                    reason: RefusalReason::IncompatibleConditioning,
                    detail,
                    ..
                }] if detail.contains("Missing empirical")
            ));
            assert_eq!(
                diff::diff_receipts(a, b).unwrap().comparison_refusals,
                compare_receipts(a, b)
            );
        }
    }

    #[test]
    fn compare_receipts_refuses_receipts_checked_against_different_std_locks() {
        let finding = || compared_finding("c1", base_record(), vec![]);
        let left = receipt_with("body_a", vec![finding()]);
        let mut right = receipt_with(
            "body_a",
            vec![finding(), {
                let mut only_right = finding();
                only_right.obligation_id = "c2".to_string();
                only_right
            }],
        );
        assert!(matches!(
            compare_receipts(&left, &right).as_slice(),
            [
                ComparisonVerdict::Comparable { .. },
                ComparisonVerdict::Refused {
                    reason: RefusalReason::MissingAsset,
                    ..
                }
            ]
        ));

        right.envelope.std_lock_sha256 = "other_std_sha".to_string();
        let verdicts = compare_receipts(&left, &right);
        assert_eq!(verdicts.len(), 2);
        for (verdict, expected) in verdicts.iter().zip(["c1", "c2"]) {
            assert!(matches!(
                verdict,
                ComparisonVerdict::Refused {
                    obligation_id,
                    reason: RefusalReason::IncompatibleConditioning,
                    detail,
                } if obligation_id == expected && detail.contains("Standard-library lock")
            ));
        }
    }

    #[test]
    fn builtin_registry_lists_exactly_the_methods_the_elaborator_accepts() {
        let (claim_methods, compare_methods) = plumb::syntax::elab::accepted_methods();
        let accepted: BTreeSet<&str> = claim_methods
            .iter()
            .chain(&compare_methods)
            .copied()
            .collect();
        let registry = CheckerRegistry::builtin();
        let registered: BTreeSet<&str> = registry.list().iter().map(|c| c.id.as_str()).collect();
        assert_eq!(registered, accepted);
        assert!(registry.get("bell_local_bound").is_none());
        assert_eq!(
            registry.get("lean").unwrap().evidence_method,
            EvidenceMethod::MachineCheckedCertificate
        );
        for compare in compare_methods {
            assert_eq!(
                registry.get(compare).unwrap().evidence_method,
                EvidenceMethod::StatisticalComparison,
                "{compare}"
            );
        }
    }

    #[test]
    fn compare_receipts_refuses_obligations_missing_on_either_side() {
        let left = receipt_with(
            "body_a",
            vec![compared_finding("only_left", base_record(), vec![])],
        );
        let right = receipt_with(
            "body_b",
            vec![compared_finding("only_right", base_record(), vec![])],
        );
        let verdicts = compare_receipts(&left, &right);
        assert_eq!(verdicts.len(), 2);
        assert!(matches!(
            &verdicts[0],
            ComparisonVerdict::Refused {
                obligation_id,
                reason: RefusalReason::MissingAsset,
                detail,
            } if obligation_id == "only_left" && detail.contains("right")
        ));
        assert!(matches!(
            &verdicts[1],
            ComparisonVerdict::Refused {
                obligation_id,
                reason: RefusalReason::MissingAsset,
                detail,
            } if obligation_id == "only_right" && detail.contains("left")
        ));
    }

    #[test]
    fn compare_receipts_refuses_observation_covariance_unit_and_bias_mismatches() {
        let base_left = receipt_with(
            "body_a",
            vec![compared_finding(
                "c1",
                base_record(),
                vec!["obs.shared".into()],
            )],
        );

        let mut diff_obs = base_record();
        diff_obs.observation_sha256 = "obs_sha_2".to_string();
        let r_obs = receipt_with(
            "body_b",
            vec![compared_finding("c1", diff_obs, vec!["obs.shared".into()])],
        );
        assert!(matches!(
            compare_receipts(&base_left, &r_obs).as_slice(),
            [ComparisonVerdict::Refused {
                reason: RefusalReason::IncompatibleConditioning,
                detail,
                ..
            }] if detail.contains("Observation")
        ));

        let mut diff_cov = base_record();
        diff_cov.covariance_sha256 = Some("cov_sha_2".to_string());
        let r_cov = receipt_with(
            "body_b",
            vec![compared_finding("c1", diff_cov, vec!["obs.shared".into()])],
        );
        assert!(matches!(
            compare_receipts(&base_left, &r_cov).as_slice(),
            [ComparisonVerdict::Refused {
                reason: RefusalReason::IncompatibleConditioning,
                detail,
                ..
            }] if detail.contains("Covariance")
        ));

        let mut diff_unit = base_record();
        diff_unit.unit = "mag".to_string();
        let r_unit = receipt_with(
            "body_b",
            vec![compared_finding("c1", diff_unit, vec!["obs.shared".into()])],
        );
        assert!(matches!(
            compare_receipts(&base_left, &r_unit).as_slice(),
            [ComparisonVerdict::Refused {
                reason: RefusalReason::IncompatibleConditioning,
                detail,
                ..
            }] if detail.contains("Units")
        ));

        let r_bias = receipt_with(
            "body_b",
            vec![compared_finding(
                "c1",
                base_record(),
                vec!["obs.noise".into()],
            )],
        );
        assert!(matches!(
            compare_receipts(&base_left, &r_bias).as_slice(),
            [ComparisonVerdict::Refused {
                reason: RefusalReason::IncompatibleConditioning,
                detail,
                ..
            }] if detail.contains("bias")
        ));
    }
}
