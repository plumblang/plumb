use super::*;

fn parameter_axes<'p>(
    program: &'p ElaboratedProgram,
    compare: &ResolvedCompare,
) -> BTreeMap<&'p str, Span> {
    let Some(Ok(plan)) = compare_plan(&program.resolved, Some(program), compare) else {
        return BTreeMap::new();
    };
    let local = plan.scalar_coordinates();
    plan.theory
        .into_iter()
        .flat_map(|theory| &theory.params)
        .filter(|param| !local.contains(param.name.text.as_str()))
        .map(|param| (param.name.text.as_str(), param.name.span))
        .collect()
}

/// A proven outer projection may exclude a common point. Overlap is never a witness.
fn separation<'a>(
    endpoint: &'a Finding,
    likelihood: &Finding,
    edge_axes: &BTreeMap<&str, Span>,
    scored_axes: &BTreeMap<&str, Span>,
) -> Option<(&'a str, String)> {
    for (key, limit) in &endpoint.measures {
        let Some(name) = key.strip_prefix("param.") else {
            continue;
        };
        let unit = format!("{key}.unit");
        if let Some(axis) = edge_axes.get(name)
            && scored_axes.get(name) == Some(axis)
            && let Some((a, b)) = limit.as_interval().and_then(|iv| iv.rationals())
            && let Some((c, d)) = likelihood
                .measures
                .get(key)
                .and_then(|v| v.as_interval()?.rationals())
            && let Some(u) = endpoint.measures.get(&unit)
            && likelihood.measures.get(&unit) == Some(u)
            && (b < c || d < a)
        {
            return Some((
                name,
                format!(
                    "No common `{name}` in {}. {} requires [{}, {}] and {} requires [{}, {}].",
                    u.as_str()?,
                    endpoint.obligation_id,
                    q_canonical(&a),
                    q_canonical(&b),
                    likelihood.obligation_id,
                    q_canonical(&c),
                    q_canonical(&d),
                ),
            ));
        }
    }
    None
}

pub(super) fn check_shared_support(
    program: &ElaboratedProgram,
    entries: &[&ResolvedCompare],
    findings: &BTreeMap<String, Finding>,
    joint: &mut Finding,
) {
    if !matches!(
        joint.disposition,
        Disposition::Evaluated {
            outcome: Outcome::ConditionalResult { .. }
                | Outcome::Compared { .. }
                | Outcome::Unresolved { .. },
        }
    ) {
        return;
    }
    for endpoint in entries
        .iter()
        .filter(|c| c.method.name.text == "exclusion_contour")
    {
        let edge = &findings[&endpoint.name];
        if !matches!(
            edge.disposition,
            Disposition::Evaluated {
                outcome: Outcome::Unresolved {
                    reason: UnresolvedReason::BoundTooLoose,
                    ..
                },
            }
        ) {
            continue;
        }
        let edge_axes = parameter_axes(program, endpoint);
        if edge_axes.is_empty() {
            continue;
        }
        for block in entries
            .iter()
            .filter(|c| c.method.name.text != "exclusion_contour")
        {
            let scored = &findings[&block.name];
            if !matches!(
                scored.disposition,
                Disposition::Evaluated {
                    outcome: Outcome::Compared { .. }
                }
            ) {
                continue;
            }
            let scored_axes = parameter_axes(program, block);
            let Some((name, witness)) = separation(edge, scored, &edge_axes, &scored_axes) else {
                continue;
            };
            let mut pair = (*block).clone();
            pair.observed.extend_from_slice(&endpoint.observed);
            if detect_aliased_data_leaves(program, &pair).is_some() {
                continue;
            }
            // Keep the Gaussian partition and its minimum distinct from the contour.
            joint.disposition = Disposition::Evaluated {
                outcome: Outcome::Conflict {
                    kind: ConflictKind::CertifiedEnclosure,
                    method: EvidenceMethod::StatisticalComparison,
                    witness,
                },
            };
            withhold_partial_witness(joint);
            joint
                .measures
                .insert("joint.disjoint_parameter".into(), name.into());
            joint.measures.insert(
                "joint.disjoint_checks".into(),
                format!("{},{}", endpoint.name, block.name).into(),
            );
            let included = joint
                .measures
                .get("joint.blocks")
                .and_then(|ids| ids.as_str())
                .is_some_and(|ids| ids.split(',').any(|id| id == block.name));
            let additions = std::iter::once(edge).chain((!included).then_some(scored));
            let existing = (!joint.observed.is_empty()).then_some(&*joint);
            joint.comparison_inputs =
                combined_inputs(existing.into_iter().chain(additions.clone()));
            for input in additions {
                joint.assumptions.extend_from(&input.assumptions);
                for obs in &input.observed {
                    if !joint.observed.contains(obs) {
                        joint.observed.push(obs.clone());
                    }
                }
                for bias in &input.active_biases {
                    if !joint.active_biases.contains(bias) {
                        joint.active_biases.push(bias.clone());
                    }
                }
            }
            return;
        }
    }
}
