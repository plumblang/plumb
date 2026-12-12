use super::*;
use plumb_syntax::ast::Layer;
use plumb_syntax::ir::EmpiricalSources;

/// Stop at a stochastic operand. Crossing its boundary would treat the named
/// inputs of a correctly propagated measurement as extra, exact scalar reads.
#[derive(Default)]
struct Inputs<'p> {
    roots: Vec<&'p Expr>,
    scalars: BTreeMap<SymbolId, String>,
    operands: BTreeSet<String>,
    fixed: BTreeSet<String>,
    tables: BTreeSet<DataLeaf>,
}

#[derive(Clone, Copy)]
enum Purpose<'a> {
    Declare,
    Project(&'a EmpiricalSources),
    Propagate,
}

impl<'p> Inputs<'p> {
    fn collect(
        program: &'p ElaboratedProgram,
        mut todo: Vec<Step<'p>>,
        purpose: Purpose<'_>,
    ) -> Self {
        let p = &program.resolved;
        let declaring = matches!(purpose, Purpose::Declare);
        let mut seen = BTreeSet::new();
        let mut inputs = Self::default();
        let recording = matches!(purpose, Purpose::Project(_));
        if recording {
            inputs
                .roots
                .extend(todo.iter().filter_map(|s| s.expression));
            inputs.roots.dedup_by(|a, b| std::ptr::eq(*a, *b));
        }
        while let Some(step) = todo.pop() {
            let target = &step.target;
            if recording
                && let Target::Shared(s) = target
                && let Some((expr, _)) = shared_expression(p, s)
            {
                inputs.roots.push(expr);
            }
            // An interpolation shares its grid with other ordinates. The grid
            // remains a dependency, but does not itself supply the ordinate.
            let grid = declaring && matches!(step.usage, NameUse::InterpolationCoordinate(_));
            match target {
                Target::Node(Node::Observable(name) | Node::Fit(name)) => {
                    inputs.operands.insert(name.clone());
                    continue;
                }
                Target::Node(Node::Def(d)) if p.defs[d].def.fixed.is_some() => {
                    let fixed = p.defs[d].def.fixed.as_ref().unwrap();
                    inputs.fixed.insert(fixed.source.dotted());
                    continue;
                }
                Target::Node(Node::Convention(_)) if declaring => continue,
                Target::Artifact(_) | Target::InlineRows(_) if grid => continue,
                Target::Artifact(_) | Target::InlineRows(_) => {
                    let mut data = Leaves::new(program);
                    data.terminal(target, step.usage.column(), step.counts);
                    inputs.tables.extend(data.out.leaves.into_keys());
                    if !declaring {
                        todo.extend(children(p, Some(program), &step, false));
                    }
                    continue;
                }
                Target::InlineTable(name, column) if !grid => {
                    inputs.tables.insert(DataLeaf::LiteralTable {
                        table: symbol_id(p, name),
                        column: column.map(str::to_owned),
                    });
                }
                _ => {}
            }
            if let Some(key) = node_key(p, &step)
                && seen.insert(key)
            {
                if let Some((id, name)) = fixed_origin(program, target, |id| match purpose {
                    Purpose::Declare => true,
                    Purpose::Project(source) => source.definitions.contains_key(id),
                    Purpose::Propagate => false,
                }) {
                    inputs.scalars.insert(id, name);
                }
                todo.extend(children(p, Some(program), &step, true));
            }
        }
        inputs
    }

    fn value(
        program: &'p ElaboratedProgram,
        expr: &'p Expr,
        locals: &[&str],
        purpose: Purpose<'_>,
    ) -> Self {
        let mut steps = Vec::new();
        expr_steps(
            &program.resolved,
            expr,
            Lexical::default(),
            locals,
            true,
            &mut steps,
        );
        Self::collect(program, steps, purpose)
    }
}

/// A centre (or interval endpoint) names a reading only at a primitive
/// empirical boundary. Do not assign theoretical settings, noise scales,
/// mask thresholds or transformed residuals to the measured quantity.
fn owners(program: &ElaboratedProgram) -> &EmpiricalSources {
    program.empirical_sources.get_or_init(|| {
        let mut result = EmpiricalSources::default();
        for (name, obs) in &program.resolved.observables {
            if obs.layer == Layer::Prediction {
                continue;
            }
            let mut add = |value: &Expr| {
                let inputs = Inputs::value(program, value, &[], Purpose::Declare);
                if inputs.operands.is_empty() {
                    for id in inputs.scalars.into_keys() {
                        result
                            .definitions
                            .entry(id)
                            .or_default()
                            .insert(name.clone());
                    }
                    for column in inputs.tables {
                        result
                            .columns
                            .entry(column)
                            .or_default()
                            .insert(name.clone());
                    }
                }
            };
            for stage in &obs.stages {
                match &stage.node {
                    Stage::Value(value) => add(value),
                    Stage::Noise { model, .. } => interval_endpoints(model).for_each(&mut add),
                    _ => {}
                }
            }
        }
        // A reanalysis inherits an existing input. Registering it must not
        // push its own conditions back into the original measurement.
        for readings in result
            .definitions
            .values_mut()
            .chain(result.columns.values_mut())
            .filter(|v| v.len() > 1)
        {
            let ids: BTreeSet<_> = readings
                .iter()
                .map(|name| symbol_id(&program.resolved, name))
                .collect();
            readings.retain(|name| !derived_from_peer(&program.resolved, name, &ids));
        }
        result
    })
}

fn derived_from_peer(p: &ResolvedProgram, name: &str, ids: &BTreeSet<SymbolId>) -> bool {
    let own = symbol_id(p, name);
    let mut pending = vec![name.to_owned()];
    let mut seen = BTreeSet::new();
    while let Some(n) = pending.pop() {
        let Some(obs) = p.observables.get(&n) else {
            continue;
        };
        if !seen.insert(n) {
            continue;
        }
        for stage in &obs.stages {
            if let Stage::DerivedFrom(paths) = &stage.node {
                for path in paths {
                    let source = path.dotted();
                    let id = symbol_id(p, &source);
                    if id != own && ids.contains(&id) {
                        return true;
                    }
                    pending.push(source);
                }
            }
        }
    }
    false
}

pub fn projections<'p>(
    program: &'p ElaboratedProgram,
    cmp: &'p ResolvedCompare,
) -> BTreeMap<&'p str, String> {
    let p = &program.resolved;
    if let Some((_, fit, member)) = p.fit_target(&cmp.name) {
        return fit_projections(program, &fit.decl, member);
    }
    let mut model = Vec::new();
    model_steps(
        p,
        compare_reads(p, Some(program), cmp),
        false,
        cmp,
        &mut model,
    );
    let mut decisions = Vec::new();
    covariance_steps(p, &cmp.observed, Some(cmp.model_name()), &mut decisions);
    trace(
        program,
        model,
        decisions,
        cmp.observed.iter().map(Path::dotted),
    )
}

pub(crate) fn fit_projections<'p>(
    program: &'p ElaboratedProgram,
    fit: &'p FitDecl,
    member: Option<&'p str>,
) -> BTreeMap<&'p str, String> {
    let mut calibration = Vec::new();
    fit_output_steps(&program.resolved, fit, member, &mut calibration);
    let mut decisions = Vec::new();
    fit_decision_steps(&program.resolved, fit, &mut decisions);
    trace(
        program,
        calibration,
        decisions,
        fit.observations_with_pins().map(Path::dotted),
    )
}

// In a vector, a formula with an unbound table row is evaluated separately
// for each row. Two masks of that column do not project one scalar centre.
// A reduction over a bound row, by contrast, supplies a single statistic.
fn row_formula(p: &ResolvedProgram, obs: &ResolvedObservable, value: &Expr) -> bool {
    let ExprKind::Name(path) = &value.kind else {
        return false;
    };
    if !matches!(&obs.ty, plumb_syntax::ast::Type::Named { name, .. } if name.text == "Vector") {
        return false;
    }
    let Some(def) = p.defs.get(&path.dotted()) else {
        return false;
    };
    let mut row = false;
    plumb_syntax::ast::expression_names(
        &def.def.body,
        &mut Vec::new(),
        false,
        &mut |path, usage| {
            row |= matches!(usage, NameUse::TableColumn(_)) && p.is_table_name(path, None);
        },
    );
    row
}

fn returns_reading<'p>(program: &'p ElaboratedProgram, mut e: &'p Expr, id: &SymbolId) -> bool {
    let p = &program.resolved;
    let mut seen = BTreeSet::new();
    while let ExprKind::Name(v) = &e.kind {
        let name = v.dotted();
        let Some(def) = p.defs.get(&name) else {
            break;
        };
        if symbol_id(p, &name) == *id {
            return true;
        }
        if def.def.fixed.is_some() || !seen.insert(name) {
            return false;
        }
        e = &def.def.body;
    }
    crate::claims::derivative::returns_reading(program, e, |receiver, name| {
        let node = match receiver {
            Some(t) => Node::TheoryDef(t.into(), name.into()),
            None => Node::Def(name.into()),
        };
        fixed_origin(program, &Target::Node(node), |origin| origin == id).is_some()
    })
}

fn plain_measurement(
    program: &ElaboratedProgram,
    obs: &ResolvedObservable,
) -> Option<(SymbolId, String)> {
    let [value, noise] = obs.stages.as_slice() else {
        return None;
    };
    let (Stage::Value(value), Stage::Noise { model, assuming }) = (&value.node, &noise.node) else {
        return None;
    };
    let ExprKind::Name(path) = &value.kind else {
        return None;
    };
    if obs.layer != Layer::Measurement || !assuming.is_empty() {
        return None;
    }
    let target = resolve(&program.resolved, Lexical::default(), path, NameUse::Value)?;
    let (id, _) = fixed_origin(program, &target, |_| true)?;
    Some((id, plumb_syntax::parser::dump_expr(model)))
}

// A direct repeat with the same noise and no omitted premises may be scored alone.
// A merely equivalent expression could drop a guard on the original definition.
// The joint and circularity checks still see its full stochastic identity.
fn supplies_statistic<'p>(
    program: &'p ElaboratedProgram,
    reading: &str,
    usage: Usage,
    mut supplies: impl FnMut(&'p Expr) -> bool,
) -> bool {
    let p = &program.resolved;
    if usage.describes(p, reading) {
        return false;
    }
    let obs = &p.observables[reading];
    let supplied = obs.stages.iter().any(|stage| match &stage.node {
        Stage::Value(v) => !row_formula(p, obs, v) && supplies(v),
        Stage::Noise { model, .. } => interval_endpoints(model).any(&mut supplies),
        _ => false,
    });
    if supplied
        && let Usage::Declaration(declaring, _) = usage
        && program.observable_shapes.get(reading) == program.observable_shapes.get(declaring)
    {
        let other = &p.observables[declaring];
        let stages = |o: &ResolvedObservable| {
            o.stages
                .iter()
                .map(|s| plumb_syntax::parser::dump_stage(&s.node))
                .collect::<Vec<_>>()
        };
        if obs.layer == other.layer && stages(obs) == stages(other) {
            return false;
        }
        if let Some(original) = plain_measurement(program, obs)
            && Some(original) == plain_measurement(program, other)
            && !crate::ledger::observation_has_premises(program, reading)
        {
            return false;
        }
    }
    supplied
}

// A published estimate can depend on its weights. That does not turn a
// weight into a measurement of the estimate. Its own fractional uncertainty
// or validity window can also refer to the centre it describes.
#[derive(Clone, Copy)]
enum Usage<'a> {
    Projection,
    Declaration(&'a str, &'a Expr),
    Decision(Option<&'a str>),
}

impl Usage<'_> {
    fn describes(self, p: &ResolvedProgram, reading: &str) -> bool {
        match self {
            Self::Declaration(name, _) | Self::Decision(Some(name)) => {
                reading == name || symbol_id(p, reading) == symbol_id(p, name)
            }
            _ => false,
        }
    }
}

fn trace<'p>(
    program: &'p ElaboratedProgram,
    model: Vec<Step<'p>>,
    decisions: Vec<Step<'p>>,
    observed: impl Iterator<Item = String>,
) -> BTreeMap<&'p str, String> {
    let source = owners(program);
    let mut result = BTreeMap::new();
    if source.definitions.is_empty() && source.columns.is_empty() {
        return result;
    }
    let p = &program.resolved;
    let mut todo = BTreeSet::new();
    let mut record = |inputs: Inputs, observed: &mut BTreeSet<String>, usage: Usage<'_>| {
        observed.extend(inputs.operands);
        let mut compared = BTreeSet::new();
        for (id, scalar) in inputs.scalars {
            if let Some(readings) = source.definitions.get(&id) {
                for reading in readings {
                    if !matches!(usage, Usage::Projection)
                        && !supplies_statistic(program, reading, usage, |e| {
                            returns_reading(program, e, &id)
                                || (compared.insert((reading, e.span.file.0, e.span.start))
                                    && crate::claims::derivative::repeats_estimate(
                                        program,
                                        e,
                                        &inputs.roots,
                                        matches!(usage, Usage::Decision(_)),
                                    ))
                        })
                    {
                        continue;
                    }
                    result
                        .entry(reading.as_str())
                        .or_insert_with(|| scalar.clone());
                }
            }
        }
        // A deterministic calibration projects the raw channel. Two empirical
        // declarations may instead be different reductions of that channel.
        let mut checked = BTreeSet::new();
        for table in inputs.tables {
            let Some(readings) = source.columns.get(&table) else {
                continue;
            };
            for reading in readings {
                // A column may define the reported value and its fractional
                // error. A whole image supplied again as a calibration array
                // has no such column binding.
                if usage.describes(p, reading)
                    && !matches!(
                        (usage, &table),
                        (
                            Usage::Decision(_),
                            DataLeaf::TableWhole { .. }
                                | DataLeaf::LiteralTable { column: None, .. }
                        )
                    )
                {
                    continue;
                }
                if let Usage::Declaration(_, value) = usage
                    && (!checked.insert(reading)
                        || !supplies_statistic(program, reading, usage, |e| {
                            crate::claims::derivative::same_reduction(program, value, e)
                        }))
                {
                    continue;
                }
                result
                    .entry(reading.as_str())
                    .or_insert_with(|| match &table {
                        DataLeaf::TableColumn { column, .. }
                        | DataLeaf::LiteralTable {
                            column: Some(column),
                            ..
                        } => format!("column {column}"),
                        _ => format!("data of {reading}"),
                    });
            }
        }
    };
    let project = Purpose::Project(source);
    record(
        Inputs::collect(program, model, project),
        &mut todo,
        Usage::Projection,
    );
    record(
        Inputs::collect(program, decisions, project),
        &mut todo,
        Usage::Decision(None),
    );
    todo.extend(observed);
    let mut seen = BTreeSet::new();
    while let Some(name) = todo.pop_first() {
        if !seen.insert(name.clone()) {
            continue;
        }
        let Some(obs) = p.observables.get(&name) else {
            continue;
        };
        let mut decisions = Vec::new();
        for stage in &obs.stages {
            match &stage.node {
                Stage::Value(expr) => {
                    let inputs = Inputs::value(program, expr, &[], project);
                    let usage = if inputs.operands.is_empty() && obs.layer != Layer::Prediction {
                        Usage::Declaration(&name, expr)
                    } else {
                        Usage::Projection
                    };
                    record(inputs, &mut todo, usage);
                }
                Stage::Noise { model, .. } => {
                    for (input, endpoint) in plumb_syntax::ast::noise_inputs(model) {
                        record(
                            Inputs::value(program, input, &[], project),
                            &mut todo,
                            if endpoint {
                                Usage::Declaration(&name, input)
                            } else {
                                Usage::Decision(Some(&name))
                            },
                        );
                    }
                }
                Stage::Transform { var, body } => {
                    record(
                        Inputs::value(program, body, &[&var.text], project),
                        &mut todo,
                        Usage::Projection,
                    );
                }
                Stage::Select { predicate, mode } => record(
                    Inputs::value(program, predicate, mode.predicate_locals(), project),
                    &mut todo,
                    Usage::Projection,
                ),
                _ => decision_stage_steps(p, &stage.node, &mut decisions),
            }
        }
        if !decisions.is_empty() {
            record(
                Inputs::collect(program, decisions, project),
                &mut todo,
                Usage::Decision(Some(&name)),
            );
        }
    }
    result
}

// A published reduction may explicitly hold the original centre, name its
// source in "derived from", and supply the uncertainty of the new statistic.
// Check the value for a second read without counting that citation twice.
// All external comparisons and the receipt retain the full lineage.
fn reported_inputs(
    program: &ElaboratedProgram,
    name: &str,
    sources: &BTreeSet<SymbolId>,
) -> Identity {
    let p = &program.resolved;
    let mut steps = children(
        p,
        Some(program),
        &Step::direct(Target::Node(Node::Observable(name.into()))),
        true,
    );
    steps.retain(|step| {
        step.counts || !matches!(&step.target, Target::Node(Node::Observable(other)) if sources.contains(&symbol_id(p, other)))
    });
    let mut leaves = Leaves::stochastic(program);
    leaves.run(steps, |_| {});
    leaves.out
}

// Keep uncertain operands separate from fixed calibration paths, even when
// the subtraction is split across several named observations.
fn reused_input(
    program: &ElaboratedProgram,
    cmp: &ResolvedCompare,
    readings: &mut BTreeSet<String>,
) -> Option<(String, String)> {
    let p = &program.resolved;
    let mut pending = cmp.observed.iter().map(Path::dotted).collect::<Vec<_>>();
    if p.fit_target(&cmp.name).is_none() {
        let mut model = Vec::new();
        model_steps(
            p,
            compare_reads(p, Some(program), cmp),
            false,
            cmp,
            &mut model,
        );
        pending.extend(Inputs::collect(program, model, Purpose::Propagate).operands);
    }
    let mut seen = BTreeSet::new();
    let mut held = BTreeSet::new();
    let mut reports = BTreeMap::new();
    let mut measured_tables = BTreeMap::new();
    let mut adjustments = BTreeSet::new();
    while let Some(name) = pending.pop() {
        if !seen.insert(name.clone()) {
            continue;
        }
        if let Some((_, fit, _)) = p.fit_target(&name) {
            pending.extend(fit.decl.observations_with_pins().map(Path::dotted));
            continue;
        }
        let Some(obs) = p.observables.get(&name) else {
            continue;
        };
        for stage in &obs.stages {
            let inputs = match &stage.node {
                Stage::Value(expr) => {
                    let mut inputs = Inputs::value(program, expr, &[], Purpose::Propagate);
                    if !inputs.fixed.is_empty()
                        && !inputs.operands.is_empty()
                        && crate::claims::stationary_centres(
                            p,
                            expr,
                            &inputs.operands,
                            &inputs.fixed,
                        )
                        .is_some()
                    {
                        inputs.fixed.clear();
                    }
                    inputs
                }
                Stage::Transform { var, body } => {
                    Inputs::value(program, body, &[&var.text], Purpose::Propagate)
                }
                _ => continue,
            };
            let reported = matches!(stage.node, Stage::Value(_))
                && inputs.operands.is_empty()
                && obs.layer != Layer::Prediction;
            if reported {
                readings.insert(name.clone());
                if !inputs.fixed.is_empty() {
                    let sources = inputs.fixed.iter().map(|n| symbol_id(p, n)).collect();
                    reports.insert(name.clone(), reported_inputs(program, &name, &sources));
                }
                for table in inputs.tables {
                    measured_tables.insert(table, name.clone());
                }
            } else {
                adjustments.extend(inputs.tables);
            }
            pending.extend(inputs.operands);
            held.extend(
                inputs
                    .fixed
                    .into_iter()
                    .map(|source| (source, reported.then(|| name.clone()))),
            );
        }
    }
    for (source, report) in held {
        let reference = stochastic_leaves(program, &source);
        if readings.iter().any(|input| {
            if symbol_id(p, input) == symbol_id(p, &source) {
                return true;
            }
            if report.as_ref() == Some(input) {
                overlap(program, &reference, &reports[input]).is_some()
            } else {
                overlap(program, &reference, &stochastic_leaves(program, input)).is_some()
            }
        }) {
            return Some((
                source.clone(),
                format!("an observed value conditions on its own input `{source}`"),
            ));
        }
    }
    for (column, name) in measured_tables {
        if adjustments.iter().any(|other| column.overlaps(other)) {
            return Some((
                name.clone(),
                format!(
                    "a derived value reuses a table input of `{name}` without propagating its uncertainty"
                ),
            ));
        }
    }
    None
}

pub(crate) fn discarded_uncertainty(
    program: &ElaboratedProgram,
    cmp: &ResolvedCompare,
) -> Option<(plumb_domain::RefusalReason, String, String)> {
    use plumb_domain::RefusalReason;
    let mut readings = BTreeSet::new();
    if let Some((source, detail)) = reused_input(program, cmp, &mut readings) {
        return Some((RefusalReason::CircularCalibration, source, detail));
    }
    let inputs = projections(program, cmp);
    let (&owner, scalar) = inputs.first_key_value()?;
    for (name, value) in &inputs {
        // Compare with stochastic inputs, not the adjusted result which
        // contains the projection itself by construction.
        for observed in &readings {
            if let Some(hit) = pin_overlap(program, name, observed) {
                return Some((
                    RefusalReason::CircularCalibration,
                    (*name).to_owned(),
                    format!(
                        "{} uses the scalar `{value}` from `{name}`, sharing {} with `{}`",
                        cmp.name, hit.detail, observed
                    ),
                ));
            }
        }
    }
    Some((
        RefusalReason::UnspecifiedUncertainty,
        owner.to_owned(),
        format!(
            "the scalar `{scalar}` omits the uncertainty of `{owner}`. Use the observable as an operand or explicitly condition on its centre with `fixed from {owner} assuming …`"
        ),
    ))
}
