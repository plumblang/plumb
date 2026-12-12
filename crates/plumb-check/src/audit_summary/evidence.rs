use super::Audit;
use crate::audit::records_assignment;
use plumb_domain::{
    AuditStatus, AuditUncertainty, Degeneracy, Disposition, DomainKind, EmpiricalResult,
    EvidenceMethod, Finding, NextAction, Outcome, ParameterBounds, RefusalReason, ScopeCoverage,
    SystematicsAssessment, SystematicsEvidence, TestedDomain, UnassessedReason, UnresolvedReason,
};
use plumb_syntax::ir::ResolvedProgram;
use plumb_syntax::parser::expr_text;
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct Evidence {
    pub empirical: EmpiricalResult,
    pub compared: bool,
    pub coverage: ScopeCoverage,
    pub conflicts: Vec<String>,
    pub uncertainty: AuditUncertainty,
    pub non_identifiable: BTreeMap<String, Degeneracy>,
}

impl Evidence {
    pub fn assess(
        assessed: &[&Finding],
        candidate: &BTreeSet<String>,
        joint_excluded: bool,
    ) -> Self {
        let mut complete = !assessed.is_empty() && !joint_excluded;
        let mut conflicts = BTreeSet::new();
        let mut uncertainty = AuditUncertainty::default();
        let mut non_identifiable = BTreeMap::new();
        let mut statistical_conflict = false;
        let mut compared = false;
        let mut feasible = true;
        for finding in assessed {
            let id = &finding.obligation_id;
            let Disposition::Evaluated { outcome } = &finding.disposition else {
                complete = false;
                continue;
            };
            // Controls remain required, but a control alone cannot test the selected theory.
            let selected = candidate.contains(id);
            match outcome {
                Outcome::Compared { .. } => compared |= selected,
                Outcome::ConditionalResult { .. } => {}
                Outcome::Conflict { method, .. } => {
                    statistical_conflict |=
                        selected && *method == EvidenceMethod::StatisticalComparison;
                    conflicts.insert(id.clone());
                }
                Outcome::SystematicsLimited {
                    evidence,
                    limited_by,
                    ..
                } => {
                    uncertainty.systematics_limited.insert(
                        id.clone(),
                        SystematicsAssessment {
                            evidence: *evidence,
                            limited_by: limited_by.clone(),
                        },
                    );
                    feasible &= *evidence == SystematicsEvidence::FeasibleWitness;
                    compared |= selected;
                }
                Outcome::NonIdentifiable { direction, .. } => {
                    non_identifiable.insert(id.clone(), direction.clone());
                }
                Outcome::Unresolved { reason, .. } => {
                    uncertainty.unresolved.insert(id.clone(), *reason);
                }
            }
        }
        let empirical = if statistical_conflict {
            EmpiricalResult::Conflict
        } else if complete
            && compared
            && feasible
            && conflicts.is_empty()
            && uncertainty.unresolved.is_empty()
            && non_identifiable.is_empty()
        {
            EmpiricalResult::Agreement
        } else {
            EmpiricalResult::Undetermined
        };
        Self {
            empirical,
            compared,
            coverage: if complete {
                ScopeCoverage::Complete
            } else {
                ScopeCoverage::Incomplete
            },
            conflicts: conflicts.into_iter().collect(),
            uncertainty,
            non_identifiable,
        }
    }

    pub fn statuses(
        &self,
        unused: bool,
        accommodation: bool,
        inconclusive: bool,
    ) -> (AuditStatus, Vec<AuditStatus>) {
        let mut statuses = [
            (!self.conflicts.is_empty(), AuditStatus::Contradicted),
            (
                self.coverage == ScopeCoverage::Incomplete,
                AuditStatus::Incomplete,
            ),
            (
                !self.non_identifiable.is_empty() || unused,
                AuditStatus::Unaffected,
            ),
            (
                !self.uncertainty.unresolved.is_empty(),
                AuditStatus::Unresolved,
            ),
            (
                !self.uncertainty.systematics_limited.is_empty(),
                AuditStatus::SystematicsLimited,
            ),
            (accommodation, AuditStatus::Accommodation),
            // Refits run only after the candidate passes. One proved core can coexist
            // with an inconclusive membership test for a different parameter.
            (inconclusive, AuditStatus::Unresolved),
        ]
        .into_iter()
        .filter_map(|(present, status)| present.then_some(status));
        let status = statuses.next().unwrap_or(match self.empirical {
            EmpiricalResult::Agreement => AuditStatus::Consistent,
            EmpiricalResult::Undetermined => AuditStatus::Unresolved,
            EmpiricalResult::Conflict => AuditStatus::Contradicted,
        });
        (status, statuses.collect())
    }

    pub fn next_action(
        &self,
        status: AuditStatus,
        kind: DomainKind,
        assessed: &[&Finding],
        joint_excluded: bool,
        missing_premises: bool,
    ) -> NextAction {
        match status {
            AuditStatus::Contradicted => match (self.empirical, kind) {
                (EmpiricalResult::Conflict, DomainKind::FixedPoint) => NextAction::ReviewPoint,
                (EmpiricalResult::Conflict, DomainKind::FixedSlice) => NextAction::ReviewSlice,
                _ => NextAction::ReviewConflict,
            },
            AuditStatus::Incomplete => {
                incomplete_action(assessed, joint_excluded, missing_premises)
            }
            AuditStatus::Unaffected if !self.non_identifiable.is_empty() => {
                NextAction::ConstrainDegeneracy
            }
            AuditStatus::Unaffected | AuditStatus::Accommodation => NextAction::ReduceFreedom,
            AuditStatus::Unresolved if self.empirical == EmpiricalResult::Agreement => {
                NextAction::ReviewBaseline
            }
            AuditStatus::Unresolved
                if kind != DomainKind::FixedPoint
                    && assessed.iter().any(|f| {
                        f.checker_id.as_deref() == Some("consistency_graph")
                            && matches!(
                                f.disposition,
                                Disposition::Evaluated {
                                    outcome: Outcome::Unresolved {
                                        reason: UnresolvedReason::WorkLimit
                                            | UnresolvedReason::OptimizerInconclusive,
                                        ..
                                    }
                                }
                            )
                    }) =>
            {
                NextAction::SupplyWitness
            }
            AuditStatus::Unresolved
                if self.uncertainty.unresolved.is_empty()
                    || self
                        .uncertainty
                        .unresolved
                        .values()
                        .any(|r| *r == UnresolvedReason::InsufficientPower) =>
            {
                NextAction::SupplyData
            }
            AuditStatus::Unresolved => NextAction::RefineBounds,
            AuditStatus::SystematicsLimited => NextAction::TightenOrJustify,
            AuditStatus::Consistent => NextAction::ReviewAssumptions,
        }
    }
}

fn incomplete_action(
    assessed: &[&Finding],
    joint_excluded: bool,
    missing_premises: bool,
) -> NextAction {
    let blocked = |reason| {
        assessed
            .iter()
            .any(|f| matches!(f.disposition, Disposition::Blocked { reason: r, .. } if r == reason))
    };
    if blocked(RefusalReason::MissingBridge) {
        NextAction::ProvideBridge
    } else if joint_excluded || blocked(RefusalReason::UnknownDatasetDependence) {
        NextAction::ResolveOverlap
    } else if blocked(RefusalReason::MissingAsset)
        || blocked(RefusalReason::UnspecifiedUncertainty)
        || assessed.is_empty()
        || assessed.iter().any(|f| {
            matches!(
                f.disposition,
                Disposition::Unassessed {
                    reason: UnassessedReason::OpenObligation
                }
            )
        })
    {
        NextAction::SupplyData
    } else if missing_premises || blocked(RefusalReason::MissingAssumption) {
        NextAction::CheckConditioning
    } else {
        NextAction::ResolveBlocker
    }
}

pub(super) fn tested_domain(
    audit: &Audit<'_>,
    p: &ResolvedProgram,
    free: &BTreeSet<&str>,
    candidate: &BTreeSet<String>,
    findings: &BTreeMap<String, Finding>,
    empirical: EmpiricalResult,
) -> TestedDomain {
    let theory = &p.theories[audit.theory];
    let fixed = audit.fixed.cloned().unwrap_or_default();
    let kind = if free.iter().all(|n| fixed.contains_key(*n)) {
        DomainKind::FixedPoint
    } else if free.iter().any(|n| fixed.contains_key(*n)) {
        DomainKind::FixedSlice
    } else {
        DomainKind::DeclaredDomain
    };
    let blocks = candidate
        .iter()
        .filter(|id| p.compares.contains_key(*id))
        .cloned()
        .collect::<Vec<_>>();
    let mut singletons = BTreeMap::new();
    let mut profiled = BTreeMap::new();
    let mut whole_box = BTreeMap::new();
    let mut unprobed = Vec::new();
    for param in &theory.params {
        let name = &param.name.text;
        if !free.contains(name.as_str()) {
            if let Some((lo, _)) = &param.bounds {
                singletons.insert(name.clone(), expr_text(lo, 0));
            }
        } else if !fixed.contains_key(name) {
            if let Some((lo, hi)) = &param.bounds {
                for id in &blocks {
                    let finding = &findings[id];
                    if !matches!(finding.disposition, Disposition::Evaluated { .. })
                        || !finding.assumptions.contains(&format!("{id}::box.{name}"))
                    {
                        continue;
                    }
                    let bounds = if p.compares[id].method.name.text == "exclusion_contour" {
                        &mut whole_box
                    } else {
                        &mut profiled
                    };
                    bounds
                        .entry(name.clone())
                        .or_insert_with(|| ParameterBounds {
                            lo: expr_text(lo, 0),
                            hi: expr_text(hi, 0),
                        });
                }
            }
            if !profiled.contains_key(name) && !whole_box.contains_key(name) {
                unprobed.push(name.clone());
            }
        }
    }
    let scope = &p.scopes[audit.scope];
    let witness_obligation = (empirical == EmpiricalResult::Agreement)
        .then(|| {
            // A joint witness need not coincide with any component's separate optimum.
            let joint = ["shared_witness", "global_joint"]
                .map(|gate| scope.block_id(gate))
                .into_iter()
                .find(|id| {
                    findings
                        .get(id)
                        .is_some_and(|f| f.measures.contains_key("joint.blocks"))
                });
            let mut sources = Vec::new();
            let mut included = BTreeSet::new();
            if let Some(id) = &joint {
                sources.push(id);
                if let Some(names) = findings[id].measures["joint.blocks"].as_str() {
                    included.extend(names.split(','));
                }
            }
            sources.extend(blocks.iter().filter(|id| {
                p.compares[*id].method.name.text != "exclusion_contour"
                    && !included.contains(id.as_str())
            }));
            // Independent checks may use different coordinates, or update different parts of a seed.
            // Only point to a finding that actually records the common assignment.
            sources
                .iter()
                .copied()
                .find(|id| {
                    let source = &findings[*id];
                    joint.as_ref().is_none_or(|joint| joint == *id)
                        && source
                            .measures
                            .keys()
                            .any(|key| key.starts_with("witness."))
                        && sources
                            .iter()
                            .all(|other| records_assignment(source, &findings[*other]))
                        && audit.matches_control_points(p, source, findings)
                })
                .cloned()
        })
        .flatten();
    TestedDomain {
        kind,
        theory: theory.name.clone(),
        fixed,
        singletons,
        profiled,
        whole_box,
        unprobed,
        constraints: theory
            .constraints
            .iter()
            .map(|c| expr_text(&c.predicate, 0))
            .collect(),
        proposed_witness: audit.witness.cloned(),
        witness_obligation,
    }
}
