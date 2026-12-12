use plumb_domain::verdict::{AuditObservation, ObservationLineage};
use plumb_domain::{AuditStatus, Disposition, ExecutionState, Finding, Outcome, Receipt};
use std::collections::{BTreeMap, BTreeSet};

pub(super) type Cores<'a> = BTreeMap<BTreeSet<String>, Vec<&'a AuditObservation>>;

pub(super) fn conflicts<'a>(
    receipt: &'a Receipt,
    lineage: &mut BTreeMap<&'a str, &'a ObservationLineage>,
) -> Result<(AuditStatus, Cores<'a>), String> {
    let body = &receipt.body;
    if receipt.envelope.execution != ExecutionState::Completed
        || body.scope_id.as_deref().is_none_or(|s| s.trim().is_empty())
    {
        return Err("lineage requires a completed scope audit".into());
    }
    let status = body
        .audit_summary
        .as_ref()
        .ok_or("missing audit summary")?
        .status;
    let mut counts = BTreeMap::new();
    let mut cores = Cores::new();
    for (id, finding) in &body.findings {
        if id.is_empty() || id != &finding.obligation_id {
            return Err(format!("finding key `{id}` does not match its obligation"));
        }
        *counts
            .entry(finding.disposition.class_key().to_string())
            .or_insert(0) += 1;
        if !matches!(
            finding.disposition,
            Disposition::Evaluated {
                outcome: Outcome::Conflict { .. }
            }
        ) {
            continue;
        }
        if finding.execution != ExecutionState::Completed {
            return Err(format!("conflict `{id}` did not complete"));
        }
        if status == AuditStatus::Contradicted {
            record_cores(finding, lineage, &mut cores)
                .map_err(|error| format!("`{id}`: {error}"))?;
        }
    }
    if counts != body.coverage.counts || body.findings.len() != body.coverage.total_obligations {
        return Err("audit coverage disagrees with findings".into());
    }
    if status == AuditStatus::Contradicted && !counts.contains_key("conflict") {
        return Err("contradicted audit has no conflict finding".into());
    }
    Ok((status, cores))
}

fn record_cores<'a>(
    finding: &'a Finding,
    lineage: &mut BTreeMap<&'a str, &'a ObservationLineage>,
    result: &mut Cores<'a>,
) -> Result<(), String> {
    let mut observed = BTreeMap::new();
    let mut symbols = BTreeSet::new();
    for obs in &finding.observed {
        if [&obs.name, &obs.symbol]
            .iter()
            .any(|id| id.trim().is_empty() || id.contains([',', ';']))
        {
            return Err("invalid observation name or symbol".into());
        }
        if observed.insert(obs.name.as_str(), obs).is_some() || !symbols.insert(&obs.symbol) {
            return Err(format!("duplicate observation `{}`", obs.name));
        }
        if let Some(previous) = lineage.insert(&obs.symbol, &obs.lineage)
            && previous != &obs.lineage
        {
            return Err(format!("inconsistent lineage for `{}`", obs.symbol));
        }
    }
    let text = |key| {
        finding
            .measures
            .get(key)
            .map(|value| {
                value
                    .as_str()
                    .ok_or_else(|| format!("expected scalar metadata for `{key}`"))
            })
            .transpose()
    };
    let mut groups: BTreeSet<_> = text("conflict_cores")?
        .into_iter()
        .flat_map(|text| text.split(';'))
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .collect();
    let primary = text("conflict_core")?.filter(|s| !s.is_empty());
    if let Some(core) = primary {
        groups.insert(core);
    }
    if let Some(size) = text("conflict_core.size")?
        && !primary.is_some_and(|core| size.parse::<usize>() == Ok(core.split(',').count()))
    {
        return Err("conflict core size disagrees with its members".into());
    }
    // A joint failure without an identified core certifies no individual member.
    if groups.is_empty()
        && !finding.obligation_id.ends_with("::global_joint")
        && let [only] = finding.observed.as_slice()
    {
        groups.insert(&only.name);
    }
    for group in groups {
        let mut names = BTreeSet::new();
        for name in group.split(',').map(str::trim) {
            if name.is_empty() || !names.insert(name) {
                return Err(format!(
                    "empty or repeated member in conflict core `{group}`"
                ));
            }
        }
        // Never shrink a reported core to the subset we can resolve.
        if let Some(members) = names
            .iter()
            .map(|name| observed.get(name).copied())
            .collect::<Option<Vec<_>>>()
        {
            let symbols = members.iter().map(|obs| obs.symbol.clone()).collect();
            result.insert(symbols, members);
        }
    }
    Ok(())
}
