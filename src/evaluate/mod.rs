pub mod claims;
pub mod compare;
pub mod graph;
pub mod lean;
pub mod ledger;
pub mod linalg;
pub mod num;
pub(crate) mod roles;
mod structured;
mod table;

pub use compare::consistency;

use crate::domain::{
    ComparisonVerdict, Disposition, EvidenceMethod, Outcome, Receipt, RefusalReason,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CheckerDescriptor {
    pub id: String,
    pub summary: String,
    pub evidence_method: EvidenceMethod,
}

#[derive(Debug, Clone)]
pub struct CheckerRegistry {
    checkers: BTreeMap<String, CheckerDescriptor>,
}

impl CheckerRegistry {
    pub fn builtin() -> Self {
        let mut checkers = BTreeMap::new();
        for (id, summary, evidence_method) in [
            (
                "exact_rational",
                "Claim: exact rational arithmetic and finite table sums and products.",
                EvidenceMethod::ReviewedAnalytic,
            ),
            (
                "exact_enumeration",
                "Claim: exhaustive exact verification over finite discrete sets (e.g. Bell/CHSH vertices).",
                EvidenceMethod::ReviewedAnalytic,
            ),
            (
                "exact_symbolic",
                "Claim: exact polynomial and radical-field symbolic identity verification.",
                EvidenceMethod::ReviewedAnalytic,
            ),
            (
                "exact_scaling",
                "Claim: exact multiplicative scaling invariance and structural non-identifiability.",
                EvidenceMethod::ReviewedAnalytic,
            ),
            (
                "exact_witness",
                "Claim: exact existential or counterexample witness verification.",
                EvidenceMethod::ReviewedAnalytic,
            ),
            (
                "exact_quadrature",
                "Claim: exact polynomial integral verification.",
                EvidenceMethod::ReviewedAnalytic,
            ),
            (
                "interval_enclosure",
                "Claim: outward-rounded validated interval inequality verification.",
                EvidenceMethod::ReviewedAnalytic,
            ),
            (
                "certified_quadrature",
                "Claim: certified adaptive Gauss-Legendre quadrature refined to a relative tolerance.",
                EvidenceMethod::ReviewedAnalytic,
            ),
            (
                "finite_monotone_bound",
                "Claim: certified finite-domain theory correspondence and monotone error bounds.",
                EvidenceMethod::ReviewedAnalytic,
            ),
            (
                "asymptotic_ratio",
                "Claim: asymptotic limit ratio verification under explicit remainder premises.",
                EvidenceMethod::ReviewedAnalytic,
            ),
            (
                "sos_certificate",
                "Claim: exact lower bound of a polynomial in one finite-interval variable and one nonnegative variable entering at most quadratically, via Sturm and discriminant checks at rational critical points.",
                EvidenceMethod::ReviewedAnalytic,
            ),
            (
                "lean",
                "Claim: Lean 4 verifies a sidecar proof, local Lake theorem, or explicit counterproof (`by lean refute`) against the generated target and checks transitive axioms.",
                EvidenceMethod::MachineCheckedCertificate,
            ),
            (
                "validated_gls",
                "Fit: certified linear generalized least squares.",
                EvidenceMethod::StatisticalComparison,
            ),
            (
                "gaussian_ldlt",
                "Compare: ordered-axis SPD LDLT Gaussian comparison with shared nuisance pooling.",
                EvidenceMethod::StatisticalComparison,
            ),
            (
                "bounded_gaussian",
                "Compare: Gaussian LDLT combined with deterministic bounded-systematic box/vertex enclosures.",
                EvidenceMethod::StatisticalComparison,
            ),
            (
                "consistency_graph",
                "Compare: certified joint chi-square feasibility over parameter boxes and minimal conflict cores (MUS).",
                EvidenceMethod::StatisticalComparison,
            ),
            (
                "gaussian_bound",
                "Compare: scalar Gaussian upper/lower bound comparison (e.g. un-postselected Bell/CHSH).",
                EvidenceMethod::StatisticalComparison,
            ),
            (
                "postselected_bound",
                "Compare: post-selected Bell/CHSH comparison enforcing Larsson's detection-efficiency bound.",
                EvidenceMethod::StatisticalComparison,
            ),
            (
                "published_null_test",
                "Compare: theory comparison against a published null interval or bound.",
                EvidenceMethod::StatisticalComparison,
            ),
            (
                "exclusion_contour",
                "Compare: membership in a published upper limit or two-sided scalar interval.",
                EvidenceMethod::StatisticalComparison,
            ),
        ] {
            checkers.insert(
                id.to_string(),
                CheckerDescriptor {
                    id: id.to_string(),
                    summary: summary.to_string(),
                    evidence_method,
                },
            );
        }
        Self { checkers }
    }

    pub fn get(&self, id: &str) -> Option<&CheckerDescriptor> {
        self.checkers.get(id)
    }

    pub fn list(&self) -> Vec<&CheckerDescriptor> {
        self.checkers.values().collect()
    }
}

pub fn compare_receipts(left: &Receipt, right: &Receipt) -> Vec<ComparisonVerdict> {
    let same_body_digest = left.envelope.body_sha256 == right.envelope.body_sha256;
    let obligation_ids: BTreeSet<&String> = left
        .body
        .findings
        .keys()
        .chain(right.body.findings.keys())
        .collect();
    let mut verdicts = Vec::new();
    // Receipts checked against different standard-library revisions share no premises to compare under.
    if left.envelope.std_lock_sha256 != right.envelope.std_lock_sha256 {
        for oid in obligation_ids {
            verdicts.push(ComparisonVerdict::Refused {
                obligation_id: oid.clone(),
                reason: RefusalReason::IncompatibleConditioning,
                detail: "Standard-library lock digests differ between receipts.".to_string(),
            });
        }
        return verdicts;
    }
    for oid in obligation_ids {
        let Some(lf) = left.body.findings.get(oid) else {
            verdicts.push(ComparisonVerdict::Refused {
                obligation_id: oid.clone(),
                reason: RefusalReason::MissingAsset,
                detail: "Obligation absent from left receipt.".to_string(),
            });
            continue;
        };
        let Some(rf) = right.body.findings.get(oid) else {
            verdicts.push(ComparisonVerdict::Refused {
                obligation_id: oid.clone(),
                reason: RefusalReason::MissingAsset,
                detail: "Obligation absent from right receipt.".to_string(),
            });
            continue;
        };

        match (&lf.disposition, &rf.disposition) {
            (
                Disposition::Evaluated {
                    outcome: Outcome::Compared { record: lr },
                },
                Disposition::Evaluated {
                    outcome: Outcome::Compared { record: rr },
                },
            ) => {
                if lr.axis_sha256 != rr.axis_sha256 {
                    verdicts.push(ComparisonVerdict::Refused {
                        obligation_id: oid.clone(),
                        reason: RefusalReason::AxisMismatch,
                        detail: "Axis manifest digests differ between receipts.".to_string(),
                    });
                } else if lr.observation_sha256 != rr.observation_sha256 {
                    verdicts.push(ComparisonVerdict::Refused {
                        obligation_id: oid.clone(),
                        reason: RefusalReason::IncompatibleConditioning,
                        detail: "Observation digests differ between receipts.".to_string(),
                    });
                } else if lr.covariance_sha256 != rr.covariance_sha256 {
                    verdicts.push(ComparisonVerdict::Refused {
                        obligation_id: oid.clone(),
                        reason: RefusalReason::IncompatibleConditioning,
                        detail: "Covariance digests differ between receipts.".to_string(),
                    });
                } else if lr.conditioning != rr.conditioning || lr.metric != rr.metric {
                    verdicts.push(ComparisonVerdict::Refused {
                        obligation_id: oid.clone(),
                        reason: RefusalReason::IncompatibleConditioning,
                        detail: "Metric or conditioning differs between receipts.".to_string(),
                    });
                } else if lr.unit != rr.unit {
                    verdicts.push(ComparisonVerdict::Refused {
                        obligation_id: oid.clone(),
                        reason: RefusalReason::IncompatibleConditioning,
                        detail: "Units differ between receipts.".to_string(),
                    });
                } else if lf.active_biases != rf.active_biases {
                    verdicts.push(ComparisonVerdict::Refused {
                        obligation_id: oid.clone(),
                        reason: RefusalReason::IncompatibleConditioning,
                        detail: "Active bias stacks differ between receipts.".to_string(),
                    });
                } else {
                    verdicts.push(ComparisonVerdict::Comparable {
                        obligation_id: oid.clone(),
                        metric: lr.metric.clone(),
                        left_value: lr.value.clone(),
                        right_value: rr.value.clone(),
                        same_body_digest,
                    });
                }
            }
            _ => verdicts.push(ComparisonVerdict::Refused {
                obligation_id: oid.clone(),
                reason: RefusalReason::IncompatibleConditioning,
                detail: format!(
                    "Obligation is not a completed empirical comparison in both receipts ({} vs {}).",
                    lf.disposition.class_key(),
                    rf.disposition.class_key()
                ),
            }),
        }
    }
    verdicts
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::{
        AssumptionLedger, AttemptEnvelope, AuditBody, ComparisonRecord, CoverageMatrix,
        ExecutionState, Finding, PremiseAdmissibility,
    };

    fn compared_finding(
        oid: &str,
        record: ComparisonRecord,
        active_biases: Vec<String>,
    ) -> Finding {
        Finding {
            obligation_id: oid.to_string(),
            observed: Vec::new(),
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
            value: "1.25".to_string(),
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
                backend_point: None,
                audit_summary: None,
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
        right_rec.value = "2.50".to_string();
        let right = receipt_with(
            "body_b",
            vec![compared_finding("c1", right_rec, vec!["obs.noise".into()])],
        );
        assert_eq!(
            compare_receipts(&left, &right),
            vec![ComparisonVerdict::Comparable {
                obligation_id: "c1".to_string(),
                metric: "chi2".to_string(),
                left_value: "1.25".to_string(),
                right_value: "2.50".to_string(),
                same_body_digest: false,
            }]
        );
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
        let (claim_methods, compare_methods) = crate::syntax::elab::accepted_methods();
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
