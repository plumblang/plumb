pub mod claims;
pub mod compare;
pub mod graph;
pub mod lean;
pub mod ledger;
pub mod num;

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
        for desc in [
            CheckerDescriptor {
                id: "exact_rational".to_string(),
                summary: "Claim: exact rational arithmetic and inline table-fold verification."
                    .to_string(),
                evidence_method: EvidenceMethod::ReviewedAnalytic,
            },
            CheckerDescriptor {
                id: "exact_enumeration".to_string(),
                summary: "Claim: exhaustive exact verification over finite discrete sets (e.g. Bell/CHSH vertices)."
                    .to_string(),
                evidence_method: EvidenceMethod::ReviewedAnalytic,
            },
            CheckerDescriptor {
                id: "exact_symbolic".to_string(),
                summary: "Claim: exact polynomial and radical-field symbolic identity verification."
                    .to_string(),
                evidence_method: EvidenceMethod::ReviewedAnalytic,
            },
            CheckerDescriptor {
                id: "exact_scaling".to_string(),
                summary: "Claim: exact multiplicative scaling invariance and structural non-identifiability."
                    .to_string(),
                evidence_method: EvidenceMethod::ReviewedAnalytic,
            },
            CheckerDescriptor {
                id: "exact_witness".to_string(),
                summary: "Claim: exact existential or counterexample witness verification."
                    .to_string(),
                evidence_method: EvidenceMethod::ReviewedAnalytic,
            },
            CheckerDescriptor {
                id: "exact_quadrature".to_string(),
                summary: "Claim: exact polynomial integral verification.".to_string(),
                evidence_method: EvidenceMethod::ReviewedAnalytic,
            },
            CheckerDescriptor {
                id: "interval_enclosure".to_string(),
                summary: "Claim: outward-rounded validated interval inequality verification."
                    .to_string(),
                evidence_method: EvidenceMethod::ReviewedAnalytic,
            },
            CheckerDescriptor {
                id: "certified_quadrature".to_string(),
                summary: "Claim: certified adaptive Gauss-Legendre quadrature with rigorous remainder bounds."
                    .to_string(),
                evidence_method: EvidenceMethod::ReviewedAnalytic,
            },
            CheckerDescriptor {
                id: "finite_monotone_bound".to_string(),
                summary: "Claim: certified finite-domain theory correspondence and monotone error bounds."
                    .to_string(),
                evidence_method: EvidenceMethod::ReviewedAnalytic,
            },
            CheckerDescriptor {
                id: "asymptotic_ratio".to_string(),
                summary: "Claim: asymptotic limit ratio verification under explicit remainder premises."
                    .to_string(),
                evidence_method: EvidenceMethod::ReviewedAnalytic,
            },
            CheckerDescriptor {
                id: "sos_certificate".to_string(),
                summary: "Claim: sum-of-squares global polynomial positivity verification."
                    .to_string(),
                evidence_method: EvidenceMethod::ReviewedAnalytic,
            },
            CheckerDescriptor {
                id: "lean".to_string(),
                summary: "Claim: machine-checked Lean 4 certificate verification bound to goal SHA-256."
                    .to_string(),
                evidence_method: EvidenceMethod::MachineCheckedCertificate,
            },
            CheckerDescriptor {
                id: "gaussian_ldlt".to_string(),
                summary: "Compare: ordered-axis SPD LDLT Gaussian comparison with shared nuisance pooling."
                    .to_string(),
                evidence_method: EvidenceMethod::StatisticalComparison,
            },
            CheckerDescriptor {
                id: "bounded_gaussian".to_string(),
                summary: "Compare: Gaussian LDLT combined with deterministic bounded-systematic box/vertex enclosures."
                    .to_string(),
                evidence_method: EvidenceMethod::StatisticalComparison,
            },
            CheckerDescriptor {
                id: "consistency_graph".to_string(),
                summary: "Compare: certified joint chi-square feasibility over parameter boxes and minimal conflict cores (MUS)."
                    .to_string(),
                evidence_method: EvidenceMethod::StatisticalComparison,
            },
            CheckerDescriptor {
                id: "gaussian_bound".to_string(),
                summary: "Compare: scalar Gaussian upper/lower bound comparison (e.g. un-postselected Bell/CHSH)."
                    .to_string(),
                evidence_method: EvidenceMethod::StatisticalComparison,
            },
            CheckerDescriptor {
                id: "postselected_bound".to_string(),
                summary: "Compare: post-selected Bell/CHSH comparison enforcing Larsson's detection-efficiency bound."
                    .to_string(),
                evidence_method: EvidenceMethod::StatisticalComparison,
            },
            CheckerDescriptor {
                id: "published_null_test".to_string(),
                summary: "Compare: theory comparison against a published null interval or bound."
                    .to_string(),
                evidence_method: EvidenceMethod::StatisticalComparison,
            },
            CheckerDescriptor {
                id: "exclusion_contour".to_string(),
                summary: "Compare: published exclusion limit contour comparison.".to_string(),
                evidence_method: EvidenceMethod::StatisticalComparison,
            },
        ] {
            checkers.insert(desc.id.clone(), desc);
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
                attempt_id: "attempt-1".to_string(),
                predecessor_attempt_id: None,
                timestamp_utc: "unix:0".to_string(),
                plumb_version: "0.1.0".to_string(),
                target: "demo.plumb".to_string(),
                std_lock_sha256: "std_sha".to_string(),
                inputs_sha256: "in_sha".to_string(),
                ir_sha256: "ir_sha".to_string(),
                body_sha256: body_sha256.to_string(),
                execution: ExecutionState::Completed,
            },
            body: AuditBody {
                schema_version: "plumb.audit_body/v1".to_string(),
                ir_sha256: "ir_sha".to_string(),
                scope_id: None,
                coverage,
                findings: map,
                expectations: BTreeMap::new(),
                emitted_artifacts: BTreeMap::new(),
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
