use super::{CoreMembership, SelectedComparisons, baseline_block};
use plumb_domain::{
    Accommodation, BaselineAssessment, EmpiricalResult, PredictiveSurplus, SurplusStatus,
};
use plumb_evaluate::compare::ComparisonMemo;
use plumb_evaluate::consistency::readers::{ReaderDomain, ReaderGoal, Reads};
use plumb_evaluate::{ledger::collect_compare_ledger, roles::compare_plan};
use plumb_syntax::ir::{ElaboratedProgram, ResolvedCompare, ResolvedTheory};
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct Readers<'a> {
    selected: &'a SelectedComparisons<'a>,
    by_parameter: BTreeMap<String, BTreeSet<String>>,
    uncertain: BTreeMap<String, BTreeSet<String>>,
    unplanned: BTreeSet<String>,
    pub(super) mentioned: BTreeSet<String>,
}

impl<'a> Readers<'a> {
    pub(super) fn collect<'b>(
        program: &ElaboratedProgram,
        selected: &'a SelectedComparisons<'a>,
        comparisons: impl Iterator<Item = &'b ResolvedCompare>,
        domain: Option<&ReaderDomain>,
        memo: &ComparisonMemo<'_>,
        goal: ReaderGoal<'_>,
    ) -> Self {
        let p = &program.resolved;
        let observations =
            comparisons.flat_map(|block| block.observed.iter().map(move |path| (block, path)));
        let mut readers = Self {
            selected,
            by_parameter: BTreeMap::new(),
            uncertain: BTreeMap::new(),
            unplanned: BTreeSet::new(),
            mentioned: BTreeSet::new(),
        };
        let mut wanted = goal.wanted().clone();
        if wanted.is_empty() {
            return readers;
        }
        let mut deferred = Vec::new();
        for (block, observed) in observations {
            let query = if matches!(goal, ReaderGoal::Activity(_)) {
                wanted.retain(|name| !readers.may_read(name));
                if wanted.is_empty() {
                    return readers;
                }
                ReaderGoal::Probe(&wanted)
            } else {
                goal
            };
            let name = observed.dotted();
            let mut single = block.clone();
            single.observed = vec![observed.clone()];
            let Some(Ok(plan)) = compare_plan(p, Some(program), &single) else {
                readers.unplanned.insert(name);
                continue;
            };
            let reads = Reads::for_observation(program, &plan, &single, memo, domain, query);
            if reads.deferred {
                deferred.push((name.clone(), single, plan));
            }
            readers.record(&name, reads);
        }
        // A single possible reader anywhere suffices for the unused-parameter check.
        // Only resolve expensive terms when no other selected row settled the question.
        for (name, single, plan) in deferred {
            wanted.retain(|name| !readers.may_read(name));
            if wanted.is_empty() {
                break;
            }
            let reads = Reads::for_observation(
                program,
                &plan,
                &single,
                memo,
                domain,
                ReaderGoal::Activity(&wanted),
            );
            readers.record(&name, reads);
        }
        readers
    }

    fn record(&mut self, name: &str, reads: Reads) {
        self.mentioned.extend(reads.mentioned);
        for parameter in reads.confirmed {
            self.by_parameter
                .entry(parameter)
                .or_default()
                .insert(name.to_owned());
        }
        for parameter in reads.uncertain {
            self.uncertain
                .entry(parameter)
                .or_default()
                .insert(name.to_owned());
        }
    }

    pub(super) fn may_read(&self, name: &str) -> bool {
        self.by_parameter.contains_key(name) || self.uncertain.contains_key(name)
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
        let active = readers.keys().any(|name| self.may_read(name));
        let core = if active {
            refit()
        } else {
            CoreMembership::default()
        };
        let mut accommodated_parameters = BTreeSet::new();
        let mut inconclusive_parameters = BTreeSet::new();
        let mut touched = BTreeSet::new();
        let mut unverified_observations = self.unplanned.clone();
        for (parameter, observations) in &readers {
            let uncertain = self.uncertain.get(parameter);
            unverified_observations.extend(uncertain.into_iter().flatten().cloned());
            if !observations.is_empty()
                && observations.is_subset(&core.proved)
                && self.unplanned.is_subset(&core.proved)
                && uncertain.is_none_or(|possible| possible.is_subset(&core.proved))
            {
                accommodated_parameters.insert(parameter.clone());
                touched.extend(observations.iter().cloned());
            } else if (!observations.is_empty()
                || !self.unplanned.is_empty()
                || uncertain.is_some())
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
        for block in self
            .selected
            .effective
            .values()
            .filter(|block| block.observed.iter().any(|o| touched.contains(&o.dotted())))
        {
            let mut reduced = baseline_block(block, self.selected.theory, baseline);
            reduced.observed.retain(|o| touched.contains(&o.dotted()));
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
            unverified_observations,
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
    readers: &Readers<'_>,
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
    let mut parameters = BTreeSet::new();
    let mut conflict_core = BTreeSet::new();
    let mut relabeled_assumptions = BTreeSet::new();
    for (baseline, added) in baselines {
        if assessment.baselines.contains_key(&baseline.name) {
            continue;
        }
        let result = readers.against(program, baseline, added, || refit(baseline));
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
