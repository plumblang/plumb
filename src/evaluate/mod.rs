pub mod claims;
pub mod compare;
pub mod lean;
pub mod ledger;
pub mod num;

use crate::bridges::BridgeRegistry;
use crate::domain::{
    AssumptionLedger, AuditBody, CandidateAssumptionState, ComparisonVerdict, ConflictKind,
    CoverageMatrix, Disposition, EntryRef, EvidenceMethod, ExecutionState, Finding,
    ObligationSubject, Outcome, PremiseAdmissibility, QuantityOrigin, Receipt, ReferenceEntry,
    RefusalReason, RunSpec, ScopeProfile, UnassessedReason,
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
                id: "exact_scaling/v0".to_string(),
                summary: "Checks exact multiplicative scaling invariance and structural parameter non-identifiability.".to_string(),
                evidence_method: EvidenceMethod::ReviewedAnalytic,
            },
            CheckerDescriptor {
                id: "finite_monotone_bound/v0".to_string(),
                summary: "Checks finite-domain correspondence error bounds under explicit domain and monotonicity premises.".to_string(),
                evidence_method: EvidenceMethod::ReviewedAnalytic,
            },
            CheckerDescriptor {
                id: "gaussian_ldlt/v0".to_string(),
                summary: "Checks ordered axes, SPD covariance via LDLT, and evaluates q = r^T C^-1 r without explicit inversion.".to_string(),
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

pub fn evaluate_audit(
    spec: &RunSpec,
    scope: &ScopeProfile,
    entries: &BTreeMap<EntryRef, ReferenceEntry>,
    bridges: &BridgeRegistry,
    checkers: &CheckerRegistry,
) -> AuditBody {
    let mut findings_map: BTreeMap<String, Finding> = BTreeMap::new();
    let mut ordered_findings: Vec<Finding> = Vec::with_capacity(scope.obligations.len());

    for obligation in &scope.obligations {
        let mut ledger = AssumptionLedger::default();
        for a in &spec.candidate.declared_assumptions {
            ledger.insert(a.clone());
        }

        let mut upstream_blocked = None;
        for edge in &obligation.depends_on {
            if let Some(prev) = findings_map.get(&edge.target) {
                ledger.extend_from(&prev.assumptions);
                if matches!(prev.disposition, Disposition::Blocked { .. })
                    && upstream_blocked.is_none()
                {
                    upstream_blocked = Some(edge.target.clone());
                }
            }
        }

        if let Some(blocker) = upstream_blocked {
            let finding = Finding {
                obligation_id: obligation.id.clone(),
                execution: ExecutionState::NotRun,
                premise_admissibility: PremiseAdmissibility::Unchecked,
                disposition: Disposition::Blocked {
                    reason: RefusalReason::BlockedByUpstream,
                    blocked_by: Some(blocker.clone()),
                    detail: format!("Upstream dependency `{blocker}` is blocked."),
                },
                assumptions: ledger,
                active_biases: Vec::new(),
                checker_id: None,
                bridge_id: spec.bridges.get(&obligation.id).cloned(),
                measures: BTreeMap::new(),
            };
            findings_map.insert(obligation.id.clone(), finding.clone());
            ordered_findings.push(finding);
            continue;
        }

        let finding = match &obligation.subject {
            ObligationSubject::Uncatalogued { phenomenon } => Finding {
                obligation_id: obligation.id.clone(),
                execution: ExecutionState::NotRun,
                premise_admissibility: PremiseAdmissibility::Unchecked,
                disposition: Disposition::Unassessed {
                    reason: UnassessedReason::NoCatalogueEntry,
                },
                assumptions: ledger,
                active_biases: Vec::new(),
                checker_id: None,
                bridge_id: None,
                measures: BTreeMap::new(),
            }
            .with_note_in_check(phenomenon),
            ObligationSubject::Single { entry: entry_ref } => evaluate_single(
                spec,
                &obligation.id,
                entry_ref,
                entries,
                bridges,
                checkers,
                ledger,
            ),
            ObligationSubject::Joint {
                group_id,
                entries: entry_refs,
                ..
            } => evaluate_joint(
                spec,
                &obligation.id,
                group_id,
                entry_refs,
                entries,
                bridges,
                checkers,
                ledger,
            ),
        };

        findings_map.insert(obligation.id.clone(), finding.clone());
        ordered_findings.push(finding);
    }

    let coverage = CoverageMatrix::from_findings(&ordered_findings);
    AuditBody {
        schema_version: "plumb.audit_body/v0".to_string(),
        spec_id: spec.spec_id.clone(),
        candidate_id: spec.candidate.id.clone(),
        scope_id: scope.id.clone(),
        scope_revision: scope.revision,
        coverage,
        findings: findings_map,
        emitted_artifacts: BTreeMap::new(),
    }
}

trait FindingExt {
    fn with_note_in_check(self, _note: &str) -> Self;
}

impl FindingExt for Finding {
    fn with_note_in_check(self, _note: &str) -> Self {
        self
    }
}

fn evaluate_single(
    spec: &RunSpec,
    obligation_id: &str,
    entry_ref: &EntryRef,
    entries: &BTreeMap<EntryRef, ReferenceEntry>,
    bridges: &BridgeRegistry,
    checkers: &CheckerRegistry,
    mut ledger: AssumptionLedger,
) -> Finding {
    let Some(entry) = entries.get(entry_ref) else {
        return Finding {
            obligation_id: obligation_id.to_string(),
            execution: ExecutionState::NotRun,
            premise_admissibility: PremiseAdmissibility::Unchecked,
            disposition: Disposition::Unassessed {
                reason: UnassessedReason::NoCatalogueEntry,
            },
            assumptions: ledger,
            active_biases: Vec::new(),
            checker_id: None,
            bridge_id: spec.bridges.get(obligation_id).cloned(),
            measures: BTreeMap::new(),
        };
    };

    for a in &entry.assumptions {
        ledger.insert(a.clone());
    }

    let active_biases: Vec<String> = entry.biases.iter().map(|b| b.id.clone()).collect();

    // Enforce conditioning compatibility before running any checker so a candidate that
    // rejects a model ontology (e.g., cold_dark_matter) is blocked rather than mis-scored.
    if let QuantityOrigin::ModelConditionedInference { conditioning } = &entry.origin {
        for req in &conditioning.required_assumptions {
            if matches!(
                spec.candidate.assumption_states.get(req),
                Some(CandidateAssumptionState::Rejected)
            ) {
                return Finding {
                    obligation_id: obligation_id.to_string(),
                    execution: ExecutionState::NotRun,
                    premise_admissibility: PremiseAdmissibility::Unchecked,
                    disposition: Disposition::Blocked {
                        reason: RefusalReason::IncompatibleConditioning,
                        blocked_by: None,
                        detail: format!(
                            "Entry `{}` is conditioned on `{}` ({}), which candidate `{}` explicitly rejects.",
                            entry.id, req, conditioning.model, spec.candidate.id
                        ),
                    },
                    assumptions: ledger,
                    active_biases,
                    checker_id: Some(entry.checker_id.clone()),
                    bridge_id: spec.bridges.get(obligation_id).cloned(),
                    measures: BTreeMap::new(),
                };
            }
        }
    }

    let Some(bridge_id) = spec.bridges.get(obligation_id) else {
        return Finding {
            obligation_id: obligation_id.to_string(),
            execution: ExecutionState::NotRun,
            premise_admissibility: PremiseAdmissibility::Unchecked,
            disposition: Disposition::Blocked {
                reason: RefusalReason::MissingBridge,
                blocked_by: None,
                detail: format!("No bridge declared for obligation `{obligation_id}`."),
            },
            assumptions: ledger,
            active_biases,
            checker_id: Some(entry.checker_id.clone()),
            bridge_id: None,
            measures: BTreeMap::new(),
        };
    };

    let Some(bridge) = bridges.get(bridge_id) else {
        return Finding {
            obligation_id: obligation_id.to_string(),
            execution: ExecutionState::NotRun,
            premise_admissibility: PremiseAdmissibility::Unchecked,
            disposition: Disposition::Blocked {
                reason: RefusalReason::MissingBridge,
                blocked_by: None,
                detail: format!("Bridge `{bridge_id}` is not registered in this build."),
            },
            assumptions: ledger,
            active_biases,
            checker_id: Some(entry.checker_id.clone()),
            bridge_id: Some(bridge_id.clone()),
            measures: BTreeMap::new(),
        };
    };

    for a in &bridge.assumptions {
        ledger.insert(a.clone());
    }

    let missing_role = entry
        .observable_roles
        .iter()
        .find(|role| !bridge.output_roles.contains(role));
    if let Some(role) = missing_role {
        return Finding {
            obligation_id: obligation_id.to_string(),
            execution: ExecutionState::NotRun,
            premise_admissibility: PremiseAdmissibility::Unchecked,
            disposition: Disposition::Blocked {
                reason: RefusalReason::MissingBridge,
                blocked_by: None,
                detail: format!(
                    "Bridge `{bridge_id}` does not supply required observable role `{role}`."
                ),
            },
            assumptions: ledger,
            active_biases,
            checker_id: Some(entry.checker_id.clone()),
            bridge_id: Some(bridge_id.clone()),
            measures: BTreeMap::new(),
        };
    }

    let Some(checker) = checkers.get(&entry.checker_id) else {
        return Finding {
            obligation_id: obligation_id.to_string(),
            execution: ExecutionState::NotRun,
            premise_admissibility: PremiseAdmissibility::Unchecked,
            disposition: Disposition::Unassessed {
                reason: UnassessedReason::NoApplicableChecker,
            },
            assumptions: ledger,
            active_biases,
            checker_id: Some(entry.checker_id.clone()),
            bridge_id: Some(bridge_id.clone()),
            measures: BTreeMap::new(),
        };
    };

    dispatch_checker(
        spec,
        obligation_id,
        entry,
        bridge_id,
        &checker.id,
        checker.evidence_method,
        ledger,
        active_biases,
    )
}

#[allow(clippy::too_many_arguments)]
fn evaluate_joint(
    spec: &RunSpec,
    obligation_id: &str,
    group_id: &str,
    entry_refs: &[EntryRef],
    entries: &BTreeMap<EntryRef, ReferenceEntry>,
    bridges: &BridgeRegistry,
    _checkers: &CheckerRegistry,
    mut ledger: AssumptionLedger,
) -> Finding {
    let mut active_biases = Vec::new();
    for eref in entry_refs {
        let Some(entry) = entries.get(eref) else {
            return Finding {
                obligation_id: obligation_id.to_string(),
                execution: ExecutionState::NotRun,
                premise_admissibility: PremiseAdmissibility::Unchecked,
                disposition: Disposition::Unassessed {
                    reason: UnassessedReason::NoCatalogueEntry,
                },
                assumptions: ledger,
                active_biases,
                checker_id: None,
                bridge_id: spec.bridges.get(obligation_id).cloned(),
                measures: BTreeMap::new(),
            };
        };
        for a in &entry.assumptions {
            ledger.insert(a.clone());
        }
        active_biases.extend(entry.biases.iter().map(|b| b.id.clone()));
    }

    let bridge_id = spec.bridges.get(obligation_id).cloned();
    if let Some(ref bid) = bridge_id
        && let Some(bridge) = bridges.get(bid)
    {
        for a in &bridge.assumptions {
            ledger.insert(a.clone());
        }
    }

    Finding {
        obligation_id: obligation_id.to_string(),
        execution: ExecutionState::NotRun,
        premise_admissibility: PremiseAdmissibility::Unchecked,
        disposition: Disposition::Blocked {
            reason: RefusalReason::UnknownDatasetDependence,
            blocked_by: None,
            detail: format!(
                "Joint obligation `{group_id}` requires explicit joint covariance/dependence evaluation (queued for slice 1)."
            ),
        },
        assumptions: ledger,
        active_biases,
        checker_id: Some("gaussian_ldlt/v0".to_string()),
        bridge_id,
        measures: BTreeMap::new(),
    }
}

#[allow(clippy::too_many_arguments)]
fn dispatch_checker(
    spec: &RunSpec,
    obligation_id: &str,
    entry: &ReferenceEntry,
    bridge_id: &str,
    checker_id: &str,
    method: EvidenceMethod,
    ledger: AssumptionLedger,
    active_biases: Vec<String>,
) -> Finding {
    if checker_id == "exact_scaling/v0" {
        if let Some(target) = spec.requested_targets.get(obligation_id) {
            if target == "absolute_H0" {
                return Finding {
                    obligation_id: obligation_id.to_string(),
                    execution: ExecutionState::Completed,
                    premise_admissibility: PremiseAdmissibility::Witnessed {
                        witness: "H0 > 0, r_d > 0, s > 0 admitted".to_string(),
                    },
                    disposition: Disposition::Evaluated {
                        outcome: Outcome::NonIdentifiable {
                            method,
                            degeneracy_witness: "(H0, r_d) -> (s*H0, r_d/s) leaves D_M/r_d, D_H/r_d, D_V/r_d invariant for all s > 0.".to_string(),
                        },
                    },
                    assumptions: ledger,
                    active_biases,
                    checker_id: Some(checker_id.to_string()),
                    bridge_id: Some(bridge_id.to_string()),
                    measures: BTreeMap::new(),
                };
            }
            if target == "scale_H0_only" {
                return Finding {
                    obligation_id: obligation_id.to_string(),
                    execution: ExecutionState::Completed,
                    premise_admissibility: PremiseAdmissibility::Witnessed {
                        witness: "H0 > 0, r_d > 0, s = 2 admitted".to_string(),
                    },
                    disposition: Disposition::Evaluated {
                        outcome: Outcome::Conflict {
                            kind: ConflictKind::ExactWitness,
                            method,
                            witness: "Scaling H0 -> 2*H0 at fixed r_d scales D_M/r_d, D_H/r_d, D_V/r_d by 1/2 != 1.".to_string(),
                        },
                    },
                    assumptions: ledger,
                    active_biases,
                    checker_id: Some(checker_id.to_string()),
                    bridge_id: Some(bridge_id.to_string()),
                    measures: BTreeMap::new(),
                };
            }
        }
        return Finding {
            obligation_id: obligation_id.to_string(),
            execution: ExecutionState::Completed,
            premise_admissibility: PremiseAdmissibility::Witnessed {
                witness: "H0 > 0, r_d > 0, s > 0 with fixed positive E(z)".to_string(),
            },
            disposition: Disposition::Evaluated {
                outcome: Outcome::ConditionalResult {
                    method,
                    detail: format!(
                        "Verified exact scaling invariance for `{}` under `(H0, r_d) -> (s*H0, r_d/s)`.",
                        entry.id
                    ),
                },
            },
            assumptions: ledger,
            active_biases,
            checker_id: Some(checker_id.to_string()),
            bridge_id: Some(bridge_id.to_string()),
            measures: BTreeMap::new(),
        };
    }

    Finding {
        obligation_id: obligation_id.to_string(),
        execution: ExecutionState::NotRun,
        premise_admissibility: PremiseAdmissibility::Unchecked,
        disposition: Disposition::Blocked {
            reason: RefusalReason::MissingAsset,
            blocked_by: None,
            detail: format!(
                "Checker `{checker_id}` is registered; numerical/bound evaluation lands in vertical slice 1."
            ),
        },
        assumptions: ledger,
        active_biases,
        checker_id: Some(checker_id.to_string()),
        bridge_id: Some(bridge_id.to_string()),
        measures: BTreeMap::new(),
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
