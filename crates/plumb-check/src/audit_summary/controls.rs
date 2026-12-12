use super::{CoreMembership, common_coordinates, global_joint, refit_coordinates, refit_eligible};
use plumb_domain::{Disposition, Finding, Outcome};
use plumb_evaluate::compare::{ComparisonMemo, Factors};
use plumb_evaluate::graph::{
    cross_covariance_source, detect_aliased_data_leaves, observable_nuisance_sets,
};
use plumb_evaluate::roles::{compare_plan, comparison_theory, constraint_parameters};
use plumb_syntax::ir::{ElaboratedProgram, ResolvedCompare, ResolvedTheory, symbol_id};
use plumb_syntax::span::Span;
use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct Control<'p> {
    pub(super) compare: &'p ResolvedCompare,
    shared: Vec<&'p str>,
    can_join: bool,
}

pub(super) fn required<'a>(
    program: &'a ElaboratedProgram,
    baseline: &ResolvedTheory,
) -> BTreeMap<&'a str, Control<'a>> {
    let p = &program.resolved;
    let declarations: BTreeSet<_> = baseline.params.iter().map(|p| p.name.span).collect();
    let selected = OnceCell::new();
    p.audit_obligation_scopes
        .keys()
        .filter(|id| !p.audit_comparisons.contains(*id))
        .filter_map(|id| {
            let compare = p.compares.get(id)?;
            let theory = comparison_theory(p, compare)?;
            if !theory
                .params
                .iter()
                .any(|p| declarations.contains(&p.name.span))
            {
                return None;
            }
            let read = selected.get_or_init(|| {
                p.audit_comparisons
                    .iter()
                    .flat_map(|id| parameters(program, &p.compares[id], baseline))
                    .collect::<BTreeSet<_>>()
            });
            let used = parameters(program, compare, theory);
            let bound: BTreeSet<_> = refit_coordinates(compare)
                .map(|b| b.name.text.as_str())
                .collect();
            let mut shared = Vec::new();
            let mut can_join = symbol_id(p, &compare.model_name()) == symbol_id(p, &baseline.name);
            for param in &theory.params {
                let name = param.name.text.as_str();
                let span = param.name.span;
                // A control's explicit point can override the default box even on an
                // otherwise unread axis. Never drop it when merging the block cuts.
                if declarations.contains(&span) && bound.contains(name) {
                    can_join = false;
                    shared.push(name);
                } else if read.contains(&span) && used.contains(&span) {
                    shared.push(name);
                }
            }
            (!shared.is_empty()).then_some((
                id.as_str(),
                Control {
                    compare,
                    shared,
                    can_join,
                },
            ))
        })
        .collect()
}

fn parameters(
    program: &ElaboratedProgram,
    block: &ResolvedCompare,
    theory: &ResolvedTheory,
) -> BTreeSet<Span> {
    let p = &program.resolved;
    let read = compare_plan(p, Some(program), block)
        .and_then(Result::ok)
        .map(|plan| plan.parameters_read());
    let restricted: BTreeSet<_> = constraint_parameters(p, theory)
        .into_iter()
        .flatten()
        .collect();
    theory
        .params
        .iter()
        .filter(|param| {
            let name = param.name.text.as_str();
            restricted.contains(name) || read.as_ref().is_none_or(|names| names.contains(name))
        })
        .map(|param| param.name.span)
        .collect()
}

pub(super) fn check(
    program: &ElaboratedProgram,
    core: &mut CoreMembership,
    blocks: &BTreeMap<String, &ResolvedCompare>,
    controls: &BTreeMap<&str, Control<'_>>,
    evaluated: &BTreeMap<String, Finding>,
    memo: &ComparisonMemo,
    factors: &Factors,
) {
    let p = &program.resolved;
    let mut joint: Vec<_> = blocks
        .values()
        .copied()
        .filter(|b| b.method.name.text != "exclusion_contour")
        .collect();
    let selected_count = joint.len();
    let mut omitted = false;
    for control in controls.values() {
        let compare = control.compare;
        let eligible = evaluated.get(&compare.name).is_some_and(refit_eligible);
        if control.can_join && eligible && compare.method.name.text == "consistency_graph" {
            // A passing contour already covers the reference's entire box.
            if selected_count != 0 {
                joint.push(compare);
            }
            continue;
        }
        if eligible
            && controls.len() == 1
            && blocks.len() == 1
            && selected_count == 1
            && separate_pair(program, core, joint[0], control, evaluated)
        {
            return;
        }
        omitted = true;
    }
    if omitted {
        core.mark_possible(&blocks.values().copied().collect::<Vec<_>>());
        core.mark_possible(&controls.values().map(|c| c.compare).collect::<Vec<_>>());
    }
    if joint.len() == selected_count {
        return;
    }
    if common_coordinates(&joint) {
        let scope = &p.scopes[p.audit_scope.as_ref().expect("active scope")];
        let (finding, skipped) = global_joint(
            program,
            &scope.block_id("shared_witness"),
            &joint,
            evaluated,
            false,
            memo,
            factors,
        );
        if matches!(
            finding.disposition,
            Disposition::Evaluated {
                outcome: Outcome::Conflict { .. }
            }
        ) {
            core.record_joint(&finding, &joint);
        }
        if skipped.is_empty() && refit_eligible(&finding) {
            return;
        }
    }
    core.mark_possible(&joint);
}

// The joint kernel takes one prediction plan and one set of bindings.
// For two passing singleton checks, disjoint outer projections prove a minimal conflict.
// Overlap alone proves nothing. Agreement needs the same certified point on every shared axis.
fn separate_pair(
    program: &ElaboratedProgram,
    core: &mut CoreMembership,
    block: &ResolvedCompare,
    control: &Control<'_>,
    evaluated: &BTreeMap<String, Finding>,
) -> bool {
    let p = &program.resolved;
    let mut pair = block.clone();
    pair.observed.extend_from_slice(&control.compare.observed);
    let mut same_domain = true;
    for check in [block, control.compare] {
        let Some(Ok(plan)) = compare_plan(p, Some(program), check) else {
            return false;
        };
        same_domain &= refit_coordinates(check).next().is_none()
            && plan.theory.is_some_and(|t| t.constraints.is_empty());
        if check.observed.len() != 1
            || check.method.name.text != "consistency_graph"
            || !matches!(
                evaluated[&check.name].disposition,
                Disposition::Evaluated {
                    outcome: Outcome::Compared { .. }
                }
            )
            || plan
                .owners()
                .into_iter()
                .flat_map(|o| plan.arms_of(o))
                .any(|a| !a.shared.is_empty())
            || !observable_nuisance_sets(program, &check.observed[0].dotted())
                .1
                .is_empty()
        {
            return false;
        }
    }
    if detect_aliased_data_leaves(program, &pair).is_some()
        || cross_covariance_source(
            program,
            &pair.observed[0].dotted(),
            &pair.observed[1].dotted(),
        )
        .is_some()
    {
        return false;
    }
    let left = &evaluated[&block.name].measures;
    let right = &evaluated[&control.compare.name].measures;
    let mut matched = true;
    for name in &control.shared {
        let key = format!("param.{name}");
        let unit = format!("{key}.unit");
        if same_domain
            && left.contains_key(&unit)
            && left.get(&unit) == right.get(&unit)
            && let Some((a, b)) = left.get(&key).and_then(|v| v.as_interval()?.rationals())
            && let Some((c, d)) = right.get(&key).and_then(|v| v.as_interval()?.rationals())
            && (b < c || d < a)
        {
            core.proved.extend(pair.observed.iter().map(|o| o.dotted()));
            return true;
        }
        let key = format!("witness.{name}");
        let unit = format!("{key}.unit");
        matched &= left.get(&key).is_some_and(|v| v.as_rational().is_some())
            && left.get(&key) == right.get(&key)
            && left.contains_key(&unit)
            && left.get(&unit) == right.get(&unit);
    }
    matched
}
