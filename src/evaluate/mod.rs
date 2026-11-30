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
use std::collections::BTreeMap;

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
                summary: "Exact rational arithmetic and table-fold verification.".to_string(),
                evidence_method: EvidenceMethod::ReviewedAnalytic,
            },
            CheckerDescriptor {
                id: "exact_symbolic".to_string(),
                summary: "Exact polynomial and radical-field symbolic identity verification."
                    .to_string(),
                evidence_method: EvidenceMethod::ReviewedAnalytic,
            },
            CheckerDescriptor {
                id: "exact_scaling".to_string(),
                summary: "Exact multiplicative scaling invariance and structural non-identifiability."
                    .to_string(),
                evidence_method: EvidenceMethod::ReviewedAnalytic,
            },
            CheckerDescriptor {
                id: "exact_witness".to_string(),
                summary: "Exact counterexample witness verification.".to_string(),
                evidence_method: EvidenceMethod::ReviewedAnalytic,
            },
            CheckerDescriptor {
                id: "exact_quadrature".to_string(),
                summary: "Certified interval Gauss-Legendre quadrature verification.".to_string(),
                evidence_method: EvidenceMethod::ReviewedAnalytic,
            },
            CheckerDescriptor {
                id: "finite_monotone_bound".to_string(),
                summary: "Certified finite-domain enclosure and monotone error-bound checker."
                    .to_string(),
                evidence_method: EvidenceMethod::ReviewedAnalytic,
            },
            CheckerDescriptor {
                id: "asymptotic_ratio".to_string(),
                summary: "Asymptotic limit ratio verification under explicit remainder bounds."
                    .to_string(),
                evidence_method: EvidenceMethod::ReviewedAnalytic,
            },
            CheckerDescriptor {
                id: "sos_certificate".to_string(),
                summary: "Sum-of-squares positivity certificate verification.".to_string(),
                evidence_method: EvidenceMethod::ReviewedAnalytic,
            },
            CheckerDescriptor {
                id: "lean".to_string(),
                summary: "Machine-checked Lean 4 certificate verification bound to goal SHA-256."
                    .to_string(),
                evidence_method: EvidenceMethod::MachineCheckedCertificate,
            },
            CheckerDescriptor {
                id: "gaussian_ldlt".to_string(),
                summary: "Ordered-axis SPD LDLT Gaussian comparison with shared nuisance pooling."
                    .to_string(),
                evidence_method: EvidenceMethod::StatisticalComparison,
            },
            CheckerDescriptor {
                id: "consistency_graph".to_string(),
                summary: "Certified joint chi-square feasibility and minimal conflict cores."
                    .to_string(),
                evidence_method: EvidenceMethod::StatisticalComparison,
            },
            CheckerDescriptor {
                id: "bounded_gaussian".to_string(),
                summary: "Gaussian LDLT combined with deterministic bounded-systematic vertex/box enclosures."
                    .to_string(),
                evidence_method: EvidenceMethod::StatisticalComparison,
            },
            CheckerDescriptor {
                id: "exclusion_contour".to_string(),
                summary: "Published exclusion limit and null-bound comparison.".to_string(),
                evidence_method: EvidenceMethod::StatisticalComparison,
            },
            CheckerDescriptor {
                id: "bell_local_bound".to_string(),
                summary: "Bell/CHSH local-hidden-variable polytope and post-selection efficiency bound."
                    .to_string(),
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
    let mut verdicts = Vec::new();
    for (oid, lf) in &left.body.findings {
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
                } else if lr.conditioning != rr.conditioning || lr.metric != rr.metric {
                    verdicts.push(ComparisonVerdict::Refused {
                        obligation_id: oid.clone(),
                        reason: RefusalReason::IncompatibleConditioning,
                        detail: "Metric or conditioning differs between receipts.".to_string(),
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
