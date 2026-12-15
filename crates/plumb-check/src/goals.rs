//! Typed open goals: what a module, theory or scope still needs before its findings settle.

use super::audit::{Routed, block, promotion_chain};
use plumb_domain::goals::{GoalKind, OpenGoal, ResolutionPath, sort_goals, unit_suffix};
use plumb_domain::{
    AssumptionKind, AssumptionLedger, Disposition, Finding, RefusalReason, UnassessedReason,
};
use plumb_evaluate::graph::{Node, Target, lineage};
use plumb_evaluate::ledger::axiom_report;
use plumb_evaluate::roles::{ModelRef, missing_roles, model_ref};
use plumb_syntax::ast::{OpenResponse, Path, ScopeEntry, Stage};
use plumb_syntax::ir::{ElaboratedProgram, ResolvedCompare, ResolvedProgram};
use plumb_syntax::parser::type_text;
use plumb_syntax::resolve::entry_can_discharge;
use std::collections::{BTreeMap, BTreeSet};

/// Open goals of the findings in `roots`, attributed to the obligation that blocks each of them.
/// Goals never feed a disposition or an audit status.
pub(super) fn open_goals<'a>(
    program: &ElaboratedProgram,
    findings: &BTreeMap<String, Finding>,
    roots: impl IntoIterator<Item = &'a String>,
    routed: &Routed,
    audit_scope: Option<&str>,
) -> Vec<OpenGoal> {
    let roots: Vec<_> = roots.into_iter().collect();
    let mut causes = BTreeSet::new();
    for id in &roots {
        causes.insert(root_cause(findings, id));
    }
    let mut goals = Vec::new();
    for id in causes {
        let Some(finding) = findings.get(id) else {
            continue;
        };
        let scope = audit_scope.map(|scope| id.rsplit_once("::").map_or(scope, |(own, _)| own));
        let goals_of = Goals {
            program,
            id,
            compare: program
                .resolved
                .compares
                .contains_key(id)
                .then(|| block(&program.resolved, routed, id)),
            scope,
        };
        goals.extend(goals_of.of(finding));
    }
    goals.extend(unproved_assumption_goals(
        &program.resolved,
        roots
            .iter()
            .filter_map(|id| findings.get(*id))
            .map(|f| &f.assumptions),
    ));
    sort_goals(goals)
}

/// One goal per open premise of the reachable assumptions. These goals never block a check.
/// Only a premise the entry module could discharge suggests checkers; any other target stays an
/// acknowledged open premise with no action.
fn unproved_assumption_goals<'a>(
    p: &ResolvedProgram,
    ledgers: impl IntoIterator<Item = &'a AssumptionLedger>,
) -> Vec<OpenGoal> {
    axiom_report(ledgers, None)
        .open_premises
        .into_iter()
        .map(|assumption| {
            let mut summary = format!(
                "`{}` ({}) is not discharged",
                assumption.id,
                assumption.kind.as_str()
            );
            let statement = assumption.statement.trim();
            if !statement.is_empty() {
                summary.push_str(": ");
                summary.push_str(statement);
            }
            let mut goal =
                OpenGoal::new(GoalKind::UnprovedAssumption, None, &assumption.id, summary);
            goal.assumption_kind = Some(assumption.kind);
            if let Some(checkers) = discharge_checkers(assumption.kind)
                && entry_can_discharge(p, &assumption.id)
            {
                goal.resolution_paths = vec![ResolutionPath::DischargeAssumption {
                    needs_statement: p
                        .assumptions
                        .get(&assumption.id)
                        .is_some_and(|premise| premise.discharge.is_none()),
                    assumption_id: assumption.id,
                    suggested_checkers: checkers.iter().map(|c| (*c).to_owned()).collect(),
                }];
            }
            goal
        })
        .collect()
}

fn discharge_checkers(kind: AssumptionKind) -> Option<&'static [&'static str]> {
    match kind {
        AssumptionKind::MathematicalPremise => Some(&[
            "lean",
            "exact_symbolic",
            "interval_enclosure",
            "sos_certificate",
        ]),
        AssumptionKind::NumericalApproximation => Some(&[
            "certified_quadrature",
            "ode_residual",
            "ode_enclosure",
            "interval_enclosure",
            "lean",
        ]),
        AssumptionKind::PhysicalOntology
        | AssumptionKind::RegimeApproximation
        | AssumptionKind::CalibrationAndInstrument
        | AssumptionKind::StatisticalModel
        | AssumptionKind::ParameterDomain => None,
    }
}

fn root_cause<'a>(findings: &'a BTreeMap<String, Finding>, id: &'a str) -> &'a str {
    let mut current = id;
    let mut seen = BTreeSet::new();
    while seen.insert(current)
        && let Some(Finding {
            disposition:
                Disposition::Blocked {
                    reason: RefusalReason::BlockedByUpstream,
                    blocked_by: Some(upstream),
                    ..
                },
            ..
        }) = findings.get(current)
        && findings.contains_key(upstream)
    {
        current = upstream;
    }
    current
}

fn missing_by_observation(
    p: &ResolvedProgram,
    finding: &Finding,
) -> BTreeMap<Option<String>, BTreeSet<String>> {
    let Disposition::Blocked {
        reason: RefusalReason::IncompatibleConditioning | RefusalReason::MissingAssumption,
        blocked_by,
        ..
    } = &finding.disposition
    else {
        return BTreeMap::new();
    };
    let mut missing: BTreeMap<_, BTreeSet<_>> = finding
        .measures
        .iter()
        .filter_map(|(key, value)| {
            let observation = key.strip_prefix("conditioning.missing.")?;
            let premises = value
                .as_str()?
                .split(',')
                .filter(|v| !v.is_empty())
                .map(str::to_owned)
                .collect();
            Some((Some(observation.to_owned()), premises))
        })
        .collect();
    // A blocker can also name an observation, a checker input or a bound.
    if missing.is_empty()
        && let Some(premise) = blocked_by
            .as_ref()
            .filter(|id| p.assumptions.contains_key(*id))
    {
        missing.insert(None, BTreeSet::from([premise.clone()]));
    }
    missing
}

pub(super) fn unsatisfied_conditioning(
    p: &ResolvedProgram,
    findings: &BTreeMap<String, Finding>,
    assessed: &[&Finding],
) -> Vec<String> {
    assessed
        .iter()
        .filter_map(|f| findings.get(root_cause(findings, &f.obligation_id)))
        .flat_map(|f| missing_by_observation(p, f).into_values().flatten())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect()
}

struct Goals<'a> {
    program: &'a ElaboratedProgram,
    id: &'a str,
    compare: Option<&'a ResolvedCompare>,
    scope: Option<&'a str>,
}

pub fn response_path(r: &OpenResponse) -> ResolutionPath {
    ResolutionPath::DefineResponse {
        response_kind: r.kind,
        inputs: r.inputs.iter().map(Path::dotted).collect(),
        output: r.output.dotted(),
        requires: r.requires.iter().map(Path::dotted).collect(),
    }
}

impl Goals<'_> {
    fn open_response(&self) -> Option<OpenGoal> {
        let p = &self.program.resolved;
        let open = p.open_obligations.get(self.id)?;
        let entry = p
            .scopes
            .get(&open.scope)?
            .entries
            .iter()
            .find(|e| e.span == open.span)?;
        let ScopeEntry::Open {
            response: Some(r), ..
        } = &entry.node
        else {
            return None;
        };
        let output = r.output.dotted();
        let mut goal = OpenGoal::new(
            GoalKind::MissingResponse,
            Some(self.id),
            &output,
            open.phenomenon.clone(),
        );
        goal.expected_unit = p.roles.get(&output).map(|role| type_text(&role.ty));
        goal.role = Some(output);
        goal.resolution_paths = vec![response_path(r)];
        Some(goal)
    }

    fn of(&self, finding: &Finding) -> Vec<OpenGoal> {
        match &finding.disposition {
            Disposition::Unassessed {
                reason: UnassessedReason::OpenObligation,
            } => {
                if let Some(goal) = self.open_response() {
                    return vec![goal];
                }
                let phenomenon = finding
                    .measures
                    .get("phenomenon")
                    .and_then(plumb_domain::Measure::as_str)
                    .filter(|text| !text.is_empty())
                    .map_or_else(String::new, |text| format!(": {text}"));
                vec![self.missing_data(
                    None,
                    "open_obligation",
                    format!("open obligation `{}` has no evidence{phenomenon}", self.id),
                )]
            }
            Disposition::Blocked {
                reason:
                    reason @ (RefusalReason::UnknownDatasetDependence
                    | RefusalReason::MissingAsset
                    | RefusalReason::UnspecifiedUncertainty),
                blocked_by,
                detail,
            } if !self.program.resolved.claims.contains_key(self.id) => {
                let observation = blocked_by
                    .as_deref()
                    .filter(|name| self.program.resolved.observables.contains_key(*name))
                    .map(str::to_owned)
                    .or_else(|| self.single_observation());
                vec![self.missing_data(observation, reason.as_str(), detail.clone())]
            }
            Disposition::Blocked {
                reason: RefusalReason::MissingBridge,
                blocked_by,
                detail,
            } => self.missing_predictions(blocked_by.as_deref(), detail),
            Disposition::Blocked {
                reason:
                    reason
                    @ (RefusalReason::IncompatibleConditioning | RefusalReason::MissingAssumption),
                detail,
                ..
            } => self.broken_premises(finding, *reason, detail),
            _ => Vec::new(),
        }
    }

    fn theory(&self) -> Option<String> {
        let p = &self.program.resolved;
        match model_ref(p, self.compare?)? {
            ModelRef::Theory(theory) => Some(theory.name.clone()),
            ModelRef::Bridge(bridge) => {
                plumb_evaluate::graph::bridge_theory(p, bridge).map(|t| t.name.clone())
            }
        }
    }

    fn single_observation(&self) -> Option<String> {
        match self.compare?.observed.as_slice() {
            [only] => Some(only.dotted()),
            _ => None,
        }
    }

    fn missing_data(&self, observation: Option<String>, reason: &str, detail: String) -> OpenGoal {
        let target = observation.clone().unwrap_or_else(|| self.id.to_owned());
        let mut goal = OpenGoal::new(GoalKind::MissingData, Some(self.id), &target, detail);
        goal.observation = observation;
        goal.resolution_paths = vec![ResolutionPath::SupplyEmpiricalInput {
            target,
            reason: reason.to_owned(),
        }];
        goal
    }

    fn missing_predictions(&self, blocked_by: Option<&str>, detail: &str) -> Vec<OpenGoal> {
        let p = &self.program.resolved;
        let theory = self.theory();
        let mut missing: BTreeMap<String, (Option<String>, BTreeSet<String>)> = self
            .compare
            .map(|compare| missing_roles(self.program, compare))
            .unwrap_or_default()
            .into_iter()
            .map(|m| (m.role, (Some(m.observation), m.coordinate_axes)))
            .collect();
        if let Some(role) = blocked_by.and_then(|r| p.canonical_role(r))
            && !missing.contains_key(role)
        {
            missing.insert(
                role.to_owned(),
                (self.single_observation(), BTreeSet::new()),
            );
        }
        if missing.is_empty() {
            let mut goal = OpenGoal::new(
                GoalKind::MissingPrediction,
                Some(self.id),
                self.id,
                detail.to_owned(),
            );
            goal.theory = theory;
            goal.observation = self.single_observation();
            return vec![goal];
        }
        missing
            .into_iter()
            .map(|(role, (observation, axes))| {
                let unit = p
                    .roles
                    .get(&role)
                    .map_or_else(|| "?".to_owned(), |r| type_text(&r.ty));
                let owner = theory.clone().unwrap_or_else(|| "the model".to_owned());
                let on = observation
                    .as_ref()
                    .map_or_else(String::new, |o| format!(" for `{o}`"));
                let mut goal = OpenGoal::new(
                    GoalKind::MissingPrediction,
                    Some(self.id),
                    &role,
                    format!("`{owner}` predicts no `{role}`{}{on}", unit_suffix(&unit)),
                );
                let axes: Vec<_> = axes.into_iter().collect();
                goal.resolution_paths = theory
                    .iter()
                    .map(|theory| ResolutionPath::AddPrediction {
                        theory: theory.clone(),
                        role: role.clone(),
                        expected_unit: unit.clone(),
                        coordinate_axes: axes.clone(),
                    })
                    .collect();
                goal.observation = observation;
                goal.role = Some(role);
                goal.expected_unit = Some(unit);
                goal.coordinate_axes = axes;
                goal.theory = theory.clone();
                goal
            })
            .collect()
    }

    fn broken_premises(
        &self,
        finding: &Finding,
        reason: RefusalReason,
        detail: &str,
    ) -> Vec<OpenGoal> {
        let mut by_observation = missing_by_observation(&self.program.resolved, finding);
        if let Some(premises) = by_observation.remove(&None) {
            let observation = premises
                .iter()
                .find_map(|premise| self.requiring(premise))
                .or_else(|| self.single_observation());
            by_observation
                .entry(observation)
                .or_default()
                .extend(premises);
        }
        if by_observation.is_empty() {
            if reason != RefusalReason::MissingAssumption {
                return Vec::new();
            }
            by_observation.insert(None, BTreeSet::new());
        }
        let theory = self.theory();
        by_observation
            .into_iter()
            .map(|(observation, premises)| {
                let premises: Vec<_> = premises.into_iter().collect();
                let target = observation.clone().unwrap_or_else(|| self.id.to_owned());
                let mut summary = match &observation {
                    Some(o) if !premises.is_empty() => format!(
                        "`{o}` requires `{}`, which the model does not grant",
                        premises.join("`, `")
                    ),
                    _ => detail.to_owned(),
                };
                let refused = finding.measures.get("supersession.refused");
                if let Some(refusal) = refused {
                    summary.push_str(&format!(
                        "; the scope's supersession was refused: {refusal}"
                    ));
                }
                let mut goal =
                    OpenGoal::new(GoalKind::BrokenPremise, Some(self.id), &target, summary);
                if let Some(o) = &observation
                    && !premises.is_empty()
                {
                    let grant = ResolutionPath::GrantPremises {
                        observation: o.clone(),
                        missing_premises: premises.clone(),
                    };
                    let promotion =
                        promotion_chain(self.program, self.scope, self.id, o, &premises);
                    if let Some(deepest) = promotion.tiers.last() {
                        let revoked: BTreeSet<_> = promotion
                            .first
                            .iter()
                            .flat_map(|(_, revoked)| revoked.iter().cloned())
                            .collect();
                        goal.resolution_paths
                            .push(ResolutionPath::PromoteObservation {
                                from_observation: o.clone(),
                                to_observations: deepest.clone(),
                                missing_premises: revoked.into_iter().collect(),
                            });
                        goal.promotion_targets.clone_from(deepest);
                    } else {
                        for (deeper, revoked) in &promotion.first {
                            goal.resolution_paths
                                .push(ResolutionPath::PromoteObservation {
                                    from_observation: o.clone(),
                                    to_observations: vec![deeper.clone()],
                                    missing_premises: revoked.clone(),
                                });
                        }
                    }
                    if promotion.tiers.len() > 1 {
                        let chain: Vec<_> = std::iter::once(o.clone())
                            .chain(promotion.tiers.iter().map(|tier| tier.join(" + ")))
                            .collect();
                        goal.summary
                            .push_str(&format!("; promotion chain {}", chain.join(" -> ")));
                    }
                    if let Some(ambiguous) = &promotion.ambiguous {
                        goal.summary.push_str(&format!("; {}", ambiguous.detail()));
                    }
                    // A refused route is the referee's to fix, so the candidate's own grant comes first.
                    if refused.is_some() {
                        goal.resolution_paths.insert(0, grant);
                    } else {
                        goal.resolution_paths.push(grant);
                    }
                }
                goal.observation = observation;
                goal.missing_premises = premises;
                goal.theory = theory.clone();
                goal
            })
            .collect()
    }

    /// The observation in the compared lineage whose conditioning requires `premise`.
    fn requiring(&self, premise: &str) -> Option<String> {
        let compare = self.compare?;
        let p = &self.program.resolved;
        let roots: Vec<String> = compare.observed.iter().map(|o| o.dotted()).collect();
        let roots: Vec<&str> = roots.iter().map(String::as_str).collect();
        lineage(self.program, &roots)
            .into_iter()
            .find_map(|target| {
                let Target::Node(Node::Observable(name)) = target else {
                    return None;
                };
                p.observables[&name]
                    .stages
                    .iter()
                    .any(|stage| {
                        matches!(&stage.node, Stage::Conditioned { requires, .. }
                            if requires.iter().any(|r| r.dotted() == premise))
                    })
                    .then_some(name)
            })
    }
}
