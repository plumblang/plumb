//! Conditional places to revisit in a model, using only the audited routes and reported cores.
use super::*;
use crate::roles::observable_roles;
use plumb_domain::AuditSummary;
use serde::Serialize;

type Names = BTreeSet<String>;

#[derive(Default, Serialize)]
pub struct Revision {
    pub cores: Vec<Core>,
    pub predictions: BTreeMap<String, PredictionUse>,
    pub alternatives: Vec<Vec<String>>,
    pub alternatives_limited: bool,
    pub incomplete_core_search: Names,
    pub untraced_conflicts: BTreeMap<String, &'static str>,
}

#[derive(Serialize)]
pub struct Core {
    pub obligation: String,
    pub observations: Names,
    pub predictions: Names,
    pub rules: Names,
}

#[derive(Default, Serialize)]
pub struct PredictionUse {
    pub supplied_by: Names,
    pub recheck: Names,
}

#[derive(Default)]
struct Trace {
    predictions: Names,
    rules: Names,
}

fn trace_block(
    program: &ElaboratedProgram,
    theory: &str,
    finding: &Finding,
    predictions: &mut BTreeMap<String, PredictionUse>,
) -> Option<BTreeMap<String, Trace>> {
    let p = &program.resolved;
    let cmp = p.compares.get(&finding.obligation_id)?;
    let ModelRef::Theory(selected) = model_ref(p, cmp)? else {
        return None;
    };
    if selected.name != theory {
        return None;
    }
    // A replacement may have changed the roles since the block was declared.
    let mut routed = cmp.clone();
    routed.observed = finding
        .observed
        .iter()
        .map(|o| Path::named(&o.name, cmp.span))
        .collect();
    let plan = compare_plan(p, Some(program), &routed)?.ok()?;
    if finding.bridge_id.as_deref()? != plan.id() {
        return None;
    }
    let mut traces = BTreeMap::new();
    for obs in &finding.observed {
        let measured = p.observables.get(&obs.name)?;
        let roles = observable_roles(Some(&program.axes_roles), measured)?
            .into_iter()
            .collect::<Option<Names>>()?;
        if roles.is_empty() || roles.iter().any(|r| plan.producer(r).is_none()) {
            return None;
        }
        let mut trace = Trace::default();
        for producer in plan.closure_producers(&roles.into_iter().collect::<Vec<_>>()) {
            match producer.owner {
                Owner::Bridge(b) => {
                    let role = canonical(p, &producer.arm.label.dotted());
                    let usage = predictions.entry(role.clone()).or_default();
                    usage.supplied_by.insert(b.name.clone());
                    usage.recheck.insert(obs.symbol.clone());
                    trace.predictions.insert(role);
                }
                Owner::Reduction(r) => {
                    trace.rules.insert(canonical(p, &r.name));
                }
            }
        }
        traces.insert(obs.name.clone(), trace);
    }
    Some(traces)
}

pub fn review(
    program: &ElaboratedProgram,
    audit: &AuditSummary,
    findings: &BTreeMap<String, Finding>,
) -> Option<Revision> {
    if audit.conflicts.is_empty() {
        return None;
    }
    let mut result = Revision::default();
    let traces: BTreeMap<_, _> = findings
        .iter()
        .filter_map(|(id, f)| {
            let block = trace_block(
                program,
                &audit.tested_domain.theory,
                f,
                &mut result.predictions,
            )?;
            Some((id.as_str(), block))
        })
        .collect();
    for id in &audit.conflicts {
        let finding = &findings[id];
        if !finding
            .measures
            .get("conflict_cores.complete")
            .is_some_and(|v| v == "true")
        {
            result.incomplete_core_search.insert(id.clone());
        }
        match trace_cores(finding, &traces) {
            Ok(cores) => result.cores.extend(cores),
            Err(why) => {
                result.untraced_conflicts.insert(id.clone(), why);
            }
        }
    }
    result
        .predictions
        .retain(|role, _| result.cores.iter().any(|c| c.predictions.contains(role)));
    if result.untraced_conflicts.is_empty() && !result.cores.is_empty() {
        let inputs: Vec<_> = result.cores.iter().map(|c| c.predictions.clone()).collect();
        let (sets, complete) = consistency::minimal_hitting_sets(&inputs);
        result.alternatives = sets;
        result.alternatives_limited = !complete;
    }
    Some(result)
}

fn trace_cores(
    finding: &Finding,
    traces: &BTreeMap<&str, BTreeMap<String, Trace>>,
) -> Result<Vec<Core>, &'static str> {
    let measure = |key| finding.measures.get(key).and_then(Measure::as_str);
    let Some(cores) = measure("conflict_cores").filter(|s| !s.is_empty()) else {
        return Err("no proved minimal observation group was reported");
    };
    let blocks: Vec<_> = match measure("joint.blocks") {
        Some(blocks) => blocks.split(',').map(str::trim).collect(),
        None => vec![finding.obligation_id.as_str()],
    };
    let mut result = Vec::new();
    for group in cores.split(';') {
        let mut core = Core {
            obligation: finding.obligation_id.clone(),
            observations: Names::new(),
            predictions: Names::new(),
            rules: Names::new(),
        };
        for name in group.split(',').map(str::trim) {
            let Some(obs) = finding.observed.iter().find(|o| o.name == name) else {
                return Err("a conflict member has no recorded observation");
            };
            let mut matching = blocks
                .iter()
                .filter_map(|block| traces.get(block)?.get(name));
            let (Some(trace), None) = (matching.next(), matching.next()) else {
                return Err("the observation has no unique route through the selected theory");
            };
            core.observations.insert(obs.symbol.clone());
            core.predictions.extend(trace.predictions.iter().cloned());
            core.rules.extend(trace.rules.iter().cloned());
        }
        if core.predictions.is_empty() {
            return Err("no prediction from the selected theory feeds this conflict");
        }
        result.push(core);
    }
    Ok(result)
}
