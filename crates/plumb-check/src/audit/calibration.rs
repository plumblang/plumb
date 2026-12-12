use super::*;
use plumb_evaluate::graph::calibration_source;

#[derive(Default)]
pub(super) struct CalibrationChecks {
    pub(super) local: BTreeMap<String, Reuse>,
    pub(super) shared: Option<Reuse>,
}

#[derive(Clone)]
pub(super) struct Reuse {
    model: String,
    measurement: String,
    source: String,
}

impl Reuse {
    pub(super) fn refusal(
        &self,
        id: String,
        gate: &str,
        findings: &BTreeMap<String, Finding>,
    ) -> Finding {
        let mut joint = unresolved_gate(id, gate, "");
        joint.disposition = Disposition::Blocked {
            reason: RefusalReason::CircularCalibration,
            blocked_by: None,
            detail: format!(
                "the prediction in `{}` reads {}, which `{}` also tests",
                self.model, self.source, self.measurement
            ),
        };
        for input in [&findings[&self.model], &findings[&self.measurement]] {
            joint.assumptions.extend_from(&input.assumptions);
            for obs in &input.observed {
                if !joint.observed.contains(obs) {
                    joint.observed.push(obs.clone());
                }
            }
        }
        joint
    }
}

// One likelihood already checks its prediction against all included data.
// A separately fitted control or contour has its own prediction plan.
pub(super) fn check(
    program: &ElaboratedProgram,
    scopes: &BTreeSet<&str>,
    routed: &Routed,
    findings: &BTreeMap<String, Finding>,
    named: &BTreeMap<String, CheckInputs>,
    blocks: &BTreeSet<String>,
) -> CalibrationChecks {
    let p = &program.resolved;
    let mut members = BTreeMap::<_, BTreeSet<_>>::new();
    let mut separate = BTreeSet::new();
    let mut partitions = BTreeMap::<_, BTreeSet<_>>::new();
    for &scope in scopes {
        let entry = &p.scopes[scope];
        for id in entry
            .entries
            .iter()
            .filter_map(|e| entry.obligation_id(&e.node))
        {
            if !matches!(
                findings.get(&id).map(|f| &f.disposition),
                Some(Disposition::Evaluated { .. })
            ) {
                continue;
            }
            if named.contains_key(&id)
                || p.compares
                    .get(&id)
                    .is_some_and(|c| c.method.name.text == "exclusion_contour")
            {
                separate.insert(id.clone());
            }
            if scopes.len() > 1
                && entry.q_dmap_limit().is_some()
                && blocks.contains(&id)
                && block(p, routed, &id).method.name.text != "exclusion_contour"
            {
                partitions.entry(id.clone()).or_default().insert(scope);
            }
            if p.compares.contains_key(&id) || p.fits.contains_key(&id) {
                members.entry(id).or_default().insert(scope);
            }
        }
    }
    let mut checks = CalibrationChecks::default();
    if (separate.is_empty() && partitions.is_empty()) || members.len() < 2 {
        return checks;
    }
    for (model, left) in &members {
        if !p.compares.contains_key(model) {
            continue;
        }
        let compare = block(p, routed, model);
        for (measurement, right) in &members {
            if model == measurement
                || (!separate.contains(model)
                    && !separate.contains(measurement)
                    && (left == right
                        || (!partitions.contains_key(model)
                            && !partitions.contains_key(measurement))))
            {
                continue;
            }
            let paths: Vec<_>;
            let observed = if let Some(fit) = p.fits.get(measurement) {
                paths = fit.decl.observations_with_pins().cloned().collect();
                paths.as_slice()
            } else {
                &block(p, routed, measurement).observed
            };
            let Some(source) = calibration_source(program, compare, observed) else {
                continue;
            };
            let reuse = Reuse {
                model: model.clone(),
                measurement: measurement.clone(),
                source,
            };
            // A linked calibration can invalidate a partition in either direction.
            // A third scope's independent likelihood remains usable.
            let affected = [model, measurement]
                .into_iter()
                .filter_map(|id| partitions.get(id))
                .flatten();
            for &scope in left.intersection(right).chain(affected) {
                checks
                    .local
                    .entry(scope.to_owned())
                    .or_insert_with(|| reuse.clone());
            }
            checks.shared.get_or_insert(reuse);
        }
    }
    checks
}
