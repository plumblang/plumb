use super::{
    CoreMembership, Routed, baseline_block, block, plan_effective_parameters, scope_blocks,
};
use plumb_domain::{
    Accommodation, BaselineAssessment, EmpiricalResult, PredictiveSurplus, SurplusStatus,
};
use plumb_evaluate::{ledger::collect_compare_ledger, roles::compare_plan};
use plumb_syntax::ast::Path;
use plumb_syntax::ir::{ElaboratedProgram, ResolvedCompare, ResolvedTheory};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
struct Readers<'a> {
    by_parameter: BTreeMap<String, BTreeSet<String>>,
    unverified: BTreeSet<String>,
    paths: BTreeMap<String, &'a Path>,
    template: Option<&'a ResolvedCompare>,
}

impl<'a> Readers<'a> {
    fn collect(
        program: &'a ElaboratedProgram,
        routed: &'a Routed,
        theory: &ResolvedTheory,
    ) -> Self {
        let p = &program.resolved;
        let mut readers = Self::default();
        for id in p.active_scopes().flat_map(scope_blocks) {
            let block = block(p, routed, &id);
            readers.template.get_or_insert(block);
            for observed in &block.observed {
                let name = observed.dotted();
                readers.paths.insert(name.clone(), observed);
                let mut single = block.clone();
                single.observed = vec![observed.clone()];
                let Some(Ok(plan)) = compare_plan(p, Some(program), &single) else {
                    readers.unverified.insert(name);
                    continue;
                };
                for parameter in plan_effective_parameters(program, theory, &plan) {
                    readers
                        .by_parameter
                        .entry(parameter)
                        .or_default()
                        .insert(name.clone());
                }
            }
        }
        readers
    }

    fn against(
        &self,
        program: &ElaboratedProgram,
        baseline: &ResolvedTheory,
        added: BTreeSet<&str>,
        refit: impl FnOnce() -> CoreMembership,
    ) -> BaselineAssessment {
        let readers: BTreeMap<_, _> = added
            .into_iter()
            .map(|name| {
                (
                    name.to_owned(),
                    self.by_parameter.get(name).cloned().unwrap_or_default(),
                )
            })
            .collect();
        let active = readers
            .values()
            .any(|observations| !observations.is_empty());
        let core = if active {
            refit()
        } else {
            CoreMembership::default()
        };
        let mut accommodated_parameters = BTreeSet::new();
        let mut inconclusive_parameters = BTreeSet::new();
        let mut touched = BTreeSet::new();
        for (parameter, observations) in &readers {
            if !observations.is_empty()
                && observations.is_subset(&core.proved)
                && self.unverified.is_subset(&core.proved)
            {
                accommodated_parameters.insert(parameter.clone());
                touched.extend(observations.iter().cloned());
            } else if (!observations.is_empty() || !self.unverified.is_empty())
                && observations
                    .iter()
                    .all(|name| core.proved.contains(name) || core.possible.contains(name))
            {
                inconclusive_parameters.insert(parameter.clone());
            }
        }
        let status = if !accommodated_parameters.is_empty() {
            SurplusStatus::Accommodation
        } else if !inconclusive_parameters.is_empty() {
            SurplusStatus::Inconclusive
        } else if readers.is_empty() {
            SurplusStatus::NoAddedParameters
        } else if !active {
            SurplusStatus::NoActiveReaders
        } else if core.proved.is_empty() && core.possible.is_empty() {
            SurplusStatus::NoBaselineConflict
        } else {
            SurplusStatus::OutsideCore
        };
        let mut relabeled_assumptions = BTreeSet::new();
        if !touched.is_empty() {
            let mut reduced =
                baseline_block(self.template.expect("a reader has a scope block"), baseline);
            reduced.observed = touched
                .iter()
                .map(|name| self.paths[name].clone())
                .collect();
            relabeled_assumptions.extend(
                collect_compare_ledger(program, &reduced)
                    .assumptions
                    .into_keys()
                    .filter(|id| program.resolved.assumptions.contains_key(id)),
            );
        }
        BaselineAssessment {
            status,
            readers,
            unverified_observations: self.unverified.clone(),
            possible_core: core.possible.difference(&core.proved).cloned().collect(),
            conflict_core: core.proved,
            accommodated_parameters,
            inconclusive_parameters,
            relabeled_assumptions,
        }
    }
}

pub(super) fn assess<'a>(
    empirical: EmpiricalResult,
    program: &ElaboratedProgram,
    routed: &Routed,
    theory: &ResolvedTheory,
    baselines: impl Iterator<Item = (&'a ResolvedTheory, BTreeSet<&'a str>)>,
    refit: impl Fn(&ResolvedTheory) -> CoreMembership,
) -> (PredictiveSurplus, Option<Accommodation>) {
    let mut assessment = PredictiveSurplus {
        status: SurplusStatus::NotAssessed,
        baselines: BTreeMap::new(),
    };
    if empirical != EmpiricalResult::Agreement {
        return (assessment, None);
    }
    assessment.status = SurplusStatus::NoBaseline;
    let mut readers = None;
    let mut parameters = BTreeSet::new();
    let mut conflict_core = BTreeSet::new();
    let mut relabeled_assumptions = BTreeSet::new();
    for (baseline, added) in baselines {
        if assessment.baselines.contains_key(&baseline.name) {
            continue;
        }
        let empty = Readers::default();
        let active = if added.is_empty() {
            &empty
        } else {
            readers.get_or_insert_with(|| Readers::collect(program, routed, theory))
        };
        let result = active.against(program, baseline, added, || refit(baseline));
        if !result.accommodated_parameters.is_empty() {
            parameters.extend(result.accommodated_parameters.iter().cloned());
            conflict_core.extend(result.conflict_core.iter().cloned());
            relabeled_assumptions.extend(result.relabeled_assumptions.iter().cloned());
        }
        assessment.status = assessment.status.max(result.status);
        assessment.baselines.insert(baseline.name.clone(), result);
    }
    let accommodation = (!parameters.is_empty()).then(|| Accommodation {
        parameters: parameters.into_iter().collect(),
        conflict_core: conflict_core.into_iter().collect(),
        relabeled_assumptions: relabeled_assumptions.into_iter().collect(),
    });
    (assessment, accommodation)
}
