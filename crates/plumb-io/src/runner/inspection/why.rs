use super::{Provenance, RunnerError};
use plumb_domain::verdict::{BackendPoint, ExperimentRecord};
use plumb_domain::{
    AuditStatus, AxiomReport, ConflictKind, CoverageMatrix, Disposition, Finding, GoalKind,
    OpenGoal, Outcome, Receipt, RefusalReason, ResolutionPath, UnassessedReason, UnresolvedReason,
};
use plumb_evaluate::ledger::axiom_report;
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Serialize)]
pub struct Explanation<'a> {
    pub provenance: Provenance,
    pub scope_id: Option<&'a str>,
    pub experiment: Option<&'a ExperimentRecord>,
    pub fixed_parameters: BTreeMap<String, String>,
    pub backend_point: Option<&'a BackendPoint>,
    pub status: Option<AuditStatus>,
    pub coverage: &'a CoverageMatrix,
    pub joint_excluded: bool,
    pub finding: &'a Finding,
    pub expectation_met: Option<bool>,
    pub upstream: Vec<&'a Finding>,
    pub missing_upstream: Option<&'a str>,
    pub open_goals: Vec<&'a OpenGoal>,
    pub axioms: AxiomReport,
    pub meaning: &'static str,
    pub next_check: String,
}

pub fn explain<'a>(receipt: &'a Receipt, obligation: &str) -> Result<Explanation<'a>, RunnerError> {
    let body = &receipt.body;
    let findings = &body.findings;
    let finding = findings.get(obligation).ok_or_else(|| {
        let options = findings
            .keys()
            .map(String::as_str)
            .collect::<Vec<_>>()
            .join(", ");
        let hint = if options.is_empty() {
            "This run produced no findings.".into()
        } else {
            format!("Choose an exact obligation ID from {options}.")
        };
        RunnerError::Validation(format!("No finding named `{obligation}`. {hint}"))
    })?;
    if finding.obligation_id != obligation {
        return Err(RunnerError::Validation(
            "finding key differs from its obligation ID".into(),
        ));
    }
    let mut ids = BTreeSet::from([finding.obligation_id.as_str()]);
    let mut upstream = Vec::new();
    let mut missing_upstream = None;
    let mut root = finding;
    // Other refusals use blocked_by for roles, data or premises rather than prerequisites.
    while let Disposition::Blocked {
        reason: RefusalReason::BlockedByUpstream,
        blocked_by: Some(id),
        ..
    } = &root.disposition
    {
        if !ids.insert(id) {
            return Err(RunnerError::Validation(format!(
                "cyclic prerequisite chain at `{id}`"
            )));
        }
        let Some(previous) = findings.get(id) else {
            missing_upstream = Some(id.as_str());
            break;
        };
        if previous.obligation_id != *id {
            return Err(RunnerError::Validation(
                "upstream finding key differs from its obligation ID".into(),
            ));
        }
        upstream.push(previous);
        root = previous;
    }
    let open_goals: Vec<_> = body
        .open_goals
        .iter()
        .filter(|goal| {
            goal.block.as_deref().is_some_and(|id| ids.contains(id))
                || (goal.kind == GoalKind::UnprovedAssumption
                    && std::iter::once(finding)
                        .chain(upstream.iter().copied())
                        .any(|f| f.assumptions.contains(goal.target())))
        })
        .collect();
    let summary = body.audit_summary.as_ref();
    let joint_excluded = body
        .coverage
        .joint_excluded
        .contains(&finding.obligation_id);
    let next_check = if let Some(id) = missing_upstream {
        format!(
            "Inspect prerequisite `{id}` in its defining module. Its finding is absent from this receipt."
        )
    } else if !upstream.is_empty() {
        format!(
            "Check prerequisite `{}` first. {}",
            root.obligation_id,
            next(root, &open_goals)
        )
    } else if matches!(
        finding.disposition,
        Disposition::Evaluated {
            outcome: Outcome::Unresolved { .. }
        }
    ) && (finding.measures.contains_key("joint.blocks")
        || finding.measures.contains_key("joint.scopes")
        || matches!(
            finding.checker_id.as_deref(),
            Some("global_joint" | "shared_witness")
        ))
        && (body.coverage.incomplete.unwrap_or(0) > 0 || !body.coverage.joint_excluded.is_empty())
    {
        let mut advice = "Check coverage of the active blocks and any joint exclusions before seeking a shared witness.".to_owned();
        if let Some(id) = &body.coverage.first_blocked {
            advice.push_str(&format!(" The first blocked obligation is `{id}`."));
        }
        advice
    } else if joint_excluded
        && matches!(
            finding.disposition,
            Disposition::Evaluated {
                outcome: Outcome::Compared { .. }
            }
        )
    {
        let checks = findings
            .values()
            .filter(|f| f.measures.contains_key("joint.excluded"))
            .map(|f| f.obligation_id.as_str())
            .collect::<Vec<_>>();
        let source = if checks.is_empty() {
            "the joint check".to_owned()
        } else {
            checks.join(", ")
        };
        format!(
            "Inspect `joint.excluded` on {source} and trace the shared inputs before combining blocks."
        )
    } else {
        next(finding, &open_goals)
    };
    Ok(Explanation {
        provenance: Provenance::from(receipt),
        scope_id: body.scope_id.as_deref(),
        experiment: summary.and_then(|s| s.experiment.as_ref()),
        fixed_parameters: summary
            .map(|s| s.tested_domain.fixed.clone())
            .unwrap_or_default(),
        backend_point: body.backend_point.as_ref(),
        status: summary.map(|s| s.status),
        coverage: &body.coverage,
        joint_excluded,
        finding,
        expectation_met: body.expectations.get(obligation).copied(),
        upstream,
        missing_upstream,
        open_goals,
        axioms: axiom_report(
            findings.values().map(|f| &f.assumptions),
            Some(&finding.assumptions),
        ),
        meaning: meaning(
            &finding.disposition,
            summary.is_some_and(|s| !s.tested_domain.fixed.is_empty())
                || body.backend_point.is_some(),
        ),
        next_check,
    })
}

fn meaning(disposition: &Disposition, restricted: bool) -> &'static str {
    match disposition {
        Disposition::Blocked { .. } => {
            "Coverage gap. A prerequisite or comparability check prevented a verdict on this obligation."
        }
        Disposition::Unassessed { .. } => "Coverage gap. This obligation has no assessment.",
        Disposition::OutOfScope { .. } => {
            "This observation lies outside the applicable scope or regime."
        }
        Disposition::Evaluated { outcome } => match outcome {
            Outcome::Compared { .. } => {
                "The comparison completed under the recorded premises. Joint coverage is a separate check."
            }
            Outcome::ConditionalResult { .. } => "This result depends on the recorded premises.",
            Outcome::Conflict { .. } if restricted => {
                "The conflict applies to the tested coordinates. Other values of the fixed parameters remain untested by this finding."
            }
            Outcome::Conflict {
                kind: ConflictKind::ExactWitness,
                ..
            } => {
                "The checker found an exact witness against the claim under its recorded premises."
            }
            Outcome::Conflict {
                kind: ConflictKind::DeclaredBudgetExceeded,
                ..
            } => "The comparison exceeds the declared acceptance budget.",
            Outcome::Conflict {
                kind: ConflictKind::CertifiedEnclosure,
                ..
            } => "A certified bound rules out the claim within the tested domain.",
            Outcome::NonIdentifiable { .. } => {
                "The evidence cannot distinguish the alternatives in the degeneracy witness."
            }
            Outcome::SystematicsLimited { .. } => {
                "The recorded systematic bounds limit the conclusion."
            }
            Outcome::Unresolved { .. } => "The checker could not certify a result or a conflict.",
        },
    }
}

fn next(finding: &Finding, goals: &[&OpenGoal]) -> String {
    let advice = match &finding.disposition {
        Disposition::Blocked { reason, .. } => match reason {
            RefusalReason::MissingBridge => {
                if let Some(step) = goals
                    .iter()
                    .filter(|goal| goal.block.as_ref() == Some(&finding.obligation_id))
                    .flat_map(|goal| &goal.resolution_paths)
                    .find(|path| matches!(path, ResolutionPath::AddPrediction { .. }))
                {
                    return format!("Check whether you can {}.", step.text());
                }
                "Check the prediction or rule chain for the named role, its unit and its axes."
            }
            RefusalReason::AmbiguousBridge => {
                "Trace which predictions and rules compete for the same role."
            }
            RefusalReason::IncompatibleConditioning | RefusalReason::MissingAssumption => {
                if let Some(goal) = goals.iter().find(|g| {
                    g.block.as_ref() == Some(&finding.obligation_id)
                        && !g.missing_premises.is_empty()
                }) {
                    let mut advice = format!(
                        "Check whether the model establishes {} for this observation.",
                        goal.missing_premises.join(", ")
                    );
                    if !goal.promotion_targets.is_empty() {
                        advice.push_str(&format!(
                            " Inspect the replacement observations {}.",
                            goal.promotion_targets.join(", ")
                        ));
                    }
                    return advice;
                }
                "Check which conditioning premises the evaluated predictions establish and whether a reviewed deeper observation applies."
            }
            RefusalReason::BlockedByUpstream => {
                "Inspect the named prerequisite in the module that defines it."
            }
            RefusalReason::MissingAsset => {
                "Verify that the named data or proof input is available and matches its pin."
            }
            RefusalReason::BackendUnavailable => {
                "Check availability of the requested verification backend."
            }
            RefusalReason::Unsupported => {
                "Check that the requested operation is supported by this checker."
            }
            RefusalReason::DomainViolation => {
                "Check the supplied coordinates against the declared parameter bounds and validity conditions."
            }
            RefusalReason::UnknownDatasetDependence => {
                "Trace shared data releases and rows and check for a measured joint covariance."
            }
            RefusalReason::UnspecifiedUncertainty => {
                "Check the source for an uncertainty model and its units."
            }
            RefusalReason::AxisMismatch => {
                "Compare the row identities, units and axis order of the observation, prediction and covariance."
            }
            RefusalReason::NonPositiveDefiniteCovariance => {
                "Check the supplied covariance for duplicate rows, units and positive definiteness."
            }
            RefusalReason::UnconsumedBias => {
                "Trace the declared bias and verify that the checker models it."
            }
            RefusalReason::CircularCalibration => {
                "Trace calibration inputs back to their measurements and check for reuse of the tested data."
            }
        },
        Disposition::Unassessed {
            reason: UnassessedReason::OpenObligation,
        } => "Check what empirical evidence is available for the named phenomenon.",
        Disposition::Unassessed {
            reason: UnassessedReason::NoApplicableChecker,
        } => "Check whether a supported method covers these data and coordinates.",
        Disposition::OutOfScope { .. } => {
            "Compare the claimed regime with the applicability conditions."
        }
        Disposition::Evaluated { outcome } => match outcome {
            Outcome::Conflict {
                kind: ConflictKind::ExactWitness,
                ..
            } => "Check the exact witness against the claim and the premises it uses.",
            Outcome::Conflict { .. } => {
                if let Some(lower) = finding
                    .measures
                    .get("chi2_min")
                    .and_then(|v| v.as_interval())
                    .map(|range| range.lo.as_str())
                    .or_else(|| finding.measures.get("chi2_min.lo").and_then(|v| v.as_str()))
                {
                    return format!(
                        "Compare the certified chi2 lower bound {lower} with the declared budget at the tested coordinates. Trace any shared inputs in the conflict core."
                    );
                }
                "Check the conflict witness against the declared criterion, tested coordinates and shared inputs."
            }
            Outcome::Unresolved { reason, .. } => match reason {
                UnresolvedReason::BoundTooLoose => {
                    "Check the enclosure width against the acceptance margin."
                }
                UnresolvedReason::Timeout
                | UnresolvedReason::WorkLimit
                | UnresolvedReason::OptimizerInconclusive => {
                    "Inspect the reported limit and check a proposed witness within the same domain where supported."
                }
                UnresolvedReason::InsufficientPower => {
                    "Check which observations could distinguish the remaining alternatives."
                }
            },
            Outcome::SystematicsLimited { .. } => {
                "Trace the limiting bounded terms to their calibration sources."
            }
            Outcome::NonIdentifiable { .. } => {
                "Check which independent observable could distinguish the degenerate parameters."
            }
            Outcome::ConditionalResult { .. } => {
                "Review the premise ledger and the evidence discharging each proved premise."
            }
            Outcome::Compared { .. } => {
                "Check the recorded metric and conditions against the criterion and any shared-witness requirements."
            }
        },
    };
    advice.into()
}
