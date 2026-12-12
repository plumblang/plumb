pub mod claims;
pub mod compare;
pub mod diff;
pub mod graph;
pub mod lean;
pub mod ledger;
pub mod linalg;
pub mod num;
#[doc(hidden)]
pub mod roles;
#[doc(hidden)]
pub mod structured;
#[doc(hidden)]
pub mod table;

pub use compare::consistency;

use plumb_domain::{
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
                "Claim: exact rational arithmetic, finite table sums and products, and `and` conjunctions.",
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
                "Claim: outward-rounded validated interval inequality and `and` conjunction verification.",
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
                "ode_residual",
                "Claim: a closed-form surrogate of an initial-value problem meets its residual bound on Taylor-model cells and stays within its error bound by a logarithmic-norm Grönwall estimate over the surrogate's tube.",
                EvidenceMethod::ReviewedAnalytic,
            ),
            (
                "ode_enclosure",
                "Claim: a bound on the solution an ode_residual premise certifies, read at a time and parameter point as the piece's surrogate plus an offset within its error bound, by interval enclosure.",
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
                if let Some((reason, detail)) = comparison_mismatch(lf, lr, rf, rr) {
                    verdicts.push(ComparisonVerdict::Refused {
                        obligation_id: oid.clone(),
                        reason,
                        detail: detail.into(),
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

fn comparison_mismatch(
    left: &plumb_domain::Finding,
    lr: &plumb_domain::ComparisonRecord,
    right: &plumb_domain::Finding,
    rr: &plumb_domain::ComparisonRecord,
) -> Option<(RefusalReason, &'static str)> {
    use RefusalReason::{AxisMismatch, IncompatibleConditioning};
    let (Some(a), Some(b)) = (&left.comparison_inputs, &right.comparison_inputs) else {
        return Some((
            IncompatibleConditioning,
            "Missing empirical comparison inputs. Recheck both studies with Plumb.",
        ));
    };
    let detail = if a.units != b.units || lr.unit != rr.unit {
        "Units of observations or scores differ between receipts."
    } else if a.rows_sha256 != b.rows_sha256 || lr.axis_sha256 != rr.axis_sha256 {
        return Some((
            AxisMismatch,
            "Roles, coordinates, axis manifests or selected rows differ between receipts.",
        ));
    } else if lr.covariance_sha256 != rr.covariance_sha256 {
        "Covariance or Gaussian uncertainty differs between receipts."
    } else if a.data_sha256 != b.data_sha256
        || lr.observation_sha256 != rr.observation_sha256
        || left.observed.len() != right.observed.len()
        || left
            .observed
            .iter()
            .zip(&right.observed)
            .any(|(l, r)| l.symbol != r.symbol || l.lineage != r.lineage)
    {
        "Observation values or lineage differ between receipts."
    } else if a.conditions_sha256 != b.conditions_sha256 || lr.conditioning != rr.conditioning {
        "Premises, conditioning or acceptance criteria differ between receipts."
    } else if a.uncertainty_sha256 != b.uncertainty_sha256
        || left.active_biases != right.active_biases
    {
        "Uncertainty models or active bias stacks differ between receipts."
    } else if lr.metric != rr.metric || left.checker_id != right.checker_id {
        "Metric or comparison method differs between receipts."
    } else {
        return None;
    };
    Some((IncompatibleConditioning, detail))
}
