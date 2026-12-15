use super::{CheckCache, Provenance, RunOptions, RunnerError};
use crate::loader::{declares_scope, load_scope_in, warm_std_parses};
use crate::runner::{prepare_embedded_std, structure_diagnostics};
use plumb_check::Report;
use plumb_check::inspect::{CoordinateRole, coordinate_roles};
use plumb_domain::verdict::ExperimentRecord;
use plumb_domain::{
    AssumptionKind, AuditStatus, AxiomReport, CoverageMatrix, Disposition, OpenGoal, RefusalReason,
};
use plumb_evaluate::compare::forward::manifest_coordinates;
use plumb_evaluate::graph::{Node, Target, audit_observation, compare_upstreams, lineage};
use plumb_evaluate::ledger::{axiom_report, own_obligation_ledger};
use plumb_syntax::ast::{Judge, Path, ScopeEntry, ScopePolicy, Stage};
use plumb_syntax::ir::{ElaboratedProgram, LoadedArtifact, ObservableShape, ResolvedScope};
use plumb_syntax::parser::{expr_text, replacement_budget_text, type_text};
use plumb_syntax::span::SourceFile;
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Default, Serialize)]
pub struct Requirements {
    pub provenance: Provenance,
    pub scope_id: Option<String>,
    pub theory: Option<String>,
    pub experiment: Option<ExperimentRecord>,
    pub fixed_parameters: BTreeMap<String, String>,
    pub status: Option<AuditStatus>,
    pub scopes: BTreeMap<String, Scope>,
    pub obligations: BTreeMap<String, Obligation>,
    pub observations: BTreeMap<String, Observation>,
    pub premises: BTreeMap<String, Premise>,
    pub coverage: Option<CoverageMatrix>,
    pub open_goals: Vec<OpenGoal>,
    pub axioms: Option<AxiomReport>,
    #[serde(skip)]
    template: Option<Result<String, String>>,
}

#[derive(Debug, Default, Serialize)]
pub struct Scope {
    pub module: String,
    pub shared_scopes: Vec<String>,
    pub allowed_premises: BTreeSet<String>,
    pub policies: Vec<String>,
    pub obligations: Vec<String>,
}

#[derive(Debug, Default, Serialize)]
pub struct Obligation {
    pub declared: Vec<String>,
    pub observed: Vec<String>,
    pub required_roles: BTreeSet<String>,
    pub accept: Vec<String>,
    pub replacements: Vec<String>,
    pub prerequisites: Vec<String>,
    pub phenomenon: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub open_response: Option<plumb_domain::goals::ResolutionPath>,
    pub premises: BTreeSet<String>,
    pub checker_id: Option<String>,
    pub bridge_id: Option<String>,
    pub disposition: Option<Disposition>,
    pub supersession: Option<String>,
}

#[derive(Debug, Serialize)]
pub struct Observation {
    pub symbol: String,
    pub roles: BTreeMap<String, Role>,
    pub upstream: BTreeSet<String>,
    pub conditioning: Vec<Conditioning>,
    pub assuming: BTreeSet<String>,
}

#[derive(Debug, Default, Serialize)]
pub struct Role {
    pub expected_unit: String,
    pub coordinate_axes: BTreeSet<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub coordinates: Vec<CoordinateRole>,
}

#[derive(Debug, Serialize)]
pub struct Conditioning {
    pub observation: String,
    pub on: String,
    pub requires: Vec<String>,
    pub valid_when: Option<String>,
}

#[derive(Debug, Serialize)]
pub struct Premise {
    pub kind: AssumptionKind,
    pub statement: String,
}

/// Resolve the reference module alone, as in an audit, without manufacturing a theory or a verdict.
pub fn scope_requirements(
    scope: &str,
    options: RunOptions,
    cache: &mut CheckCache,
    template: bool,
) -> Result<Requirements, RunnerError> {
    prepare_embedded_std(std::path::Path::new("."), options.cache)?;
    let mut loaded = load_scope_in(
        scope,
        options.std_root,
        options.locked,
        options.offline,
        template,
        cache.artifacts(),
    )?;
    warm_std_parses(&loaded.modules);
    let mut owners = Vec::new();
    for (name, source) in &loaded.modules {
        if declares_scope(&loaded.parses.get(source).module, scope) {
            owners.push(name);
        }
    }
    let [owner] = owners.as_slice() else {
        return Err(RunnerError::Validation(format!(
            "expected one library scope named `{scope}`, found {}. Run `plumb list scopes`.",
            owners.len()
        )));
    };
    let import = SourceFile::new("scope discovery", format!("import {owner}\n"));
    let error = |errors: Vec<_>| {
        let sources: Vec<_> = std::iter::once(&import)
            .chain(loaded.modules.values())
            .cloned()
            .collect();
        let diagnostics = structure_diagnostics(&errors, &sources);
        RunnerError::Diagnostics {
            path: scope.to_owned(),
            rendered: diagnostics.iter().map(|d| d.rendered.as_str()).collect(),
            diagnostics,
        }
    };
    let prepared = plumb_check::ParsedProgram::read(
        std::slice::from_ref(&import),
        &loaded.modules,
        Some(scope),
        &mut loaded.parses,
    )
    .and_then(|parsed| parsed.prepare(&loaded.store, None))
    .map_err(error)?;
    // The import has no entry obligations. Ask for the deferred artifact diagnostics too.
    let report = plumb_check::check_with_lean_evidence(&prepared, &Default::default(), None);
    if plumb_check::has_errors(&report.diagnostics) {
        return Err(error(report.diagnostics));
    }
    let program = prepared.program;
    let mut requirements = Requirements {
        provenance: Provenance {
            std_lock_sha256: loaded.std_lock_sha256,
            inputs_sha256: crate::evidence::sha256_hex(&serde_json::to_vec(&(
                &loaded.inputs_sha256,
                scope,
            ))?),
            ir_sha256: program.ir_sha256.clone(),
            plumb_version: env!("CARGO_PKG_VERSION").to_owned(),
            ..Default::default()
        },
        scope_id: Some(scope.to_owned()),
        ..Default::default()
    };
    requirements.declarations(&program);
    requirements.template = template.then(|| build_template(&requirements, &program, scope));
    Ok(requirements)
}

impl Requirements {
    /// Source is available only for scope-only inspection; ordinary reports keep their shape.
    pub fn template(&self) -> Result<&str, RunnerError> {
        match self.template.as_ref() {
            Some(Ok(source)) => Ok(source),
            Some(Err(reason)) => Err(RunnerError::Validation(reason.clone())),
            None => Err(RunnerError::Validation(
                "a template requires --scope without a candidate file".into(),
            )),
        }
    }

    pub(in crate::runner) fn record(
        &mut self,
        program: &ElaboratedProgram,
        theory: Option<&str>,
        report: &Report,
    ) {
        *self = Self::default();
        if plumb_check::has_errors(&report.diagnostics) {
            return;
        }
        self.scope_id.clone_from(&report.scope_id);
        self.theory = theory.map(str::to_owned);
        if let Some(summary) = &report.audit_summary {
            self.status = Some(summary.status);
            self.experiment.clone_from(&summary.experiment);
            self.fixed_parameters
                .clone_from(&summary.tested_domain.fixed);
        }
        self.coverage = Some(report.coverage.clone());
        self.open_goals.clone_from(&report.open_goals);
        self.axioms = Some(axiom_report(
            report.findings.values().map(|f| &f.assumptions),
            None,
        ));
        let (_, mut dependencies) = plumb_check::obligation_plan(program);
        for (id, finding) in &report.findings {
            let mut prerequisites = dependencies.remove(id).unwrap_or_default();
            if let Disposition::Blocked {
                reason: RefusalReason::BlockedByUpstream,
                blocked_by: Some(blocker),
                ..
            } = &finding.disposition
                && !prerequisites.contains(blocker)
            {
                prerequisites.push(blocker.clone());
            }
            for premise in finding.assumptions.assumptions.values() {
                self.premises
                    .entry(premise.id.clone())
                    .or_insert_with(|| Premise {
                        kind: premise.kind,
                        statement: premise.statement.clone(),
                    });
            }
            self.obligations.insert(
                id.clone(),
                Obligation {
                    observed: finding.observed.iter().map(|o| o.name.clone()).collect(),
                    checker_id: finding.checker_id.clone(),
                    bridge_id: finding.bridge_id.clone(),
                    disposition: Some(finding.disposition.clone()),
                    prerequisites,
                    premises: finding.assumptions.assumptions.keys().cloned().collect(),
                    supersession: finding
                        .measures
                        .get("supersession")
                        .and_then(|v| v.as_str())
                        .map(str::to_owned),
                    ..Default::default()
                },
            );
        }
        self.declarations(program);
    }

    fn declarations(&mut self, program: &ElaboratedProgram) {
        let p = &program.resolved;
        if let Some(primary) = self.scope_id.as_deref() {
            for id in p.scope_closure(primary) {
                let scope = &p.scopes[id];
                let module = p
                    .symbol_origins
                    .get(id)
                    .map(|(m, _)| m.clone())
                    .unwrap_or_default();
                self.scopes.insert(
                    id.to_owned(),
                    Scope::read(scope, module, &mut self.obligations),
                );
            }
        }
        for (id, obligation) in &mut self.obligations {
            let prediction_required = if let Some(cmp) = p.compares.get(id) {
                obligation.declared = cmp.observed.iter().map(Path::dotted).collect();
                if obligation.supersession.is_some() && !obligation.observed.is_empty() {
                    // The initial plan predates promotion. Only the recorded route applies here.
                    let mut routed = cmp.clone();
                    routed.observed = obligation
                        .observed
                        .iter()
                        .map(|name| Path::named(name, cmp.span))
                        .collect();
                    let suppliers = obligation.premises.iter().filter_map(|name| {
                        Some(p.assumptions.get(name)?.discharging_claim()?.dotted())
                    });
                    for dep in compare_upstreams(program, &routed)
                        .into_iter()
                        .chain(suppliers)
                    {
                        if !obligation.prerequisites.contains(&dep) {
                            obligation.prerequisites.push(dep);
                        }
                    }
                }
                if !p.is_scope_block(id) {
                    obligation.accept = cmp
                        .judges
                        .iter()
                        .filter_map(|j| match &j.node {
                            Judge::Accept(expr) => Some(expr_text(expr, 0)),
                            _ => None,
                        })
                        .collect();
                }
                plumb_evaluate::roles::model_ref(p, cmp).is_some()
            } else if let Some(fit) = p.fits.get(id) {
                obligation.declared = fit
                    .decl
                    .observations_with_pins()
                    .map(Path::dotted)
                    .collect();
                false
            } else {
                // Before a candidate exists, audit blocks have no lowered comparison.
                !obligation.declared.is_empty()
            };
            if obligation.disposition.is_none() {
                obligation.premises = own_obligation_ledger(program, id)
                    .assumptions
                    .into_keys()
                    .collect();
            }
            for name in obligation.declared.iter().chain(&obligation.observed) {
                self.observations
                    .entry(name.clone())
                    .or_insert_with(|| Observation::read(program, name));
            }
            let active = if obligation.supersession.is_some() || !obligation.observed.is_empty() {
                &obligation.observed
            } else {
                &obligation.declared
            };
            for name in active {
                let observation = &self.observations[name];
                if prediction_required {
                    obligation
                        .required_roles
                        .extend(observation.roles.keys().cloned());
                }
                if obligation.disposition.is_none() {
                    obligation.premises.extend(observation.premises().cloned());
                    for dep in &observation.upstream {
                        if !obligation.prerequisites.contains(dep) {
                            obligation.prerequisites.push(dep.clone());
                        }
                    }
                }
            }
        }
        for id in self
            .observations
            .values()
            .flat_map(Observation::premises)
            .chain(self.obligations.values().flat_map(|o| &o.premises))
            .chain(self.scopes.values().flat_map(|s| &s.allowed_premises))
        {
            if let Some(premise) = p.assumptions.get(id) {
                self.premises.entry(id.clone()).or_insert_with(|| Premise {
                    kind: premise.kind,
                    statement: premise.statement.clone(),
                });
            }
        }
    }
}

fn build_template(
    requirements: &Requirements,
    program: &ElaboratedProgram,
    primary: &str,
) -> Result<String, String> {
    let p = &program.resolved;
    let unsupported = |reason: String| format!("cannot template scope `{primary}`: {reason}");
    let owner = requirements
        .scopes
        .get(primary)
        .map(|scope| scope.module.as_str())
        .filter(|module| !module.is_empty())
        .ok_or_else(|| unsupported("scope owner is unavailable".into()))?;
    let mut roles = BTreeMap::<String, (String, BTreeSet<String>)>::new();
    let mut open = BTreeSet::new();
    let superseded: BTreeSet<_> = p
        .observables
        .values()
        .flat_map(|observable| &observable.stages)
        .filter_map(|stage| match &stage.node {
            Stage::Supersedes { target, .. } => Some(target.dotted()),
            _ => None,
        })
        .collect();
    for scope_name in requirements.scopes.keys() {
        let declared = &p.scopes[scope_name];
        for entry in &declared.entries {
            let Some(id) = declared.obligation_id(&entry.node) else {
                continue;
            };
            match &entry.node {
                ScopeEntry::Open { .. } => {
                    open.insert(id);
                }
                ScopeEntry::Obligation { .. } => {
                    return Err(unsupported(format!(
                        "`{id}` is a referenced check; only direct scalar observation blocks are supported"
                    )));
                }
                ScopeEntry::AuditBlock {
                    observed,
                    accept,
                    replacements,
                    ..
                } => {
                    if accept.is_empty() || !replacements.is_empty() {
                        return Err(unsupported(format!(
                            "`{id}` has an endpoint or replacement budget; its prediction requirements may change"
                        )));
                    }
                    let requirement = &requirements.obligations[&id];
                    let mut block_roles = BTreeSet::new();
                    for observation in observed {
                        let name = observation.dotted();
                        if !p.observables.contains_key(&name) {
                            return Err(unsupported(format!(
                                "`{id}` references `{name}` outside a declared observation"
                            )));
                        }
                        let Some(ObservableShape::Scalar { role, .. }) =
                            program.observable_shapes.get(&name)
                        else {
                            return Err(unsupported(format!(
                                "`{id}` observes `{name}` without a scalar role; vector or non-observation templates are unsupported"
                            )));
                        };
                        let Some(decl) = p.roles.get(role) else {
                            return Err(unsupported(format!(
                                "`{id}` has no declared role for `{name}`"
                            )));
                        };
                        if !decl.coordinates.is_empty() {
                            return Err(unsupported(format!(
                                "`{id}` needs the coordinate-dependent role `{role}`; its argument and model cannot be inferred"
                            )));
                        }
                        let Some(observation_info) = requirements.observations.get(&name) else {
                            return Err(unsupported(format!(
                                "`{id}` has no resolved observation details for `{name}`"
                            )));
                        };
                        if observation_info.roles.len() != 1
                            || !observation_info.roles.contains_key(role)
                        {
                            return Err(unsupported(format!(
                                "`{id}` has ambiguous prediction roles for `{name}`"
                            )));
                        }
                        if !observation_info.conditioning.is_empty() || superseded.contains(&name) {
                            return Err(unsupported(format!(
                                "`{id}` has conditioning or supersession; required roles depend on candidate premises"
                            )));
                        }
                        let expected_unit = &observation_info.roles[role].expected_unit;
                        let (unit, blocks) = roles
                            .entry(role.clone())
                            .or_insert_with(|| (expected_unit.clone(), BTreeSet::new()));
                        if unit != expected_unit {
                            return Err(unsupported(format!(
                                "role `{role}` has inconsistent expected units"
                            )));
                        }
                        blocks.insert(format!("{id} (accept {})", requirement.accept.join(", ")));
                        block_roles.insert(role.clone());
                    }
                    if block_roles != requirement.required_roles {
                        return Err(unsupported(format!(
                            "`{id}` has prediction requirements beyond its direct scalar observations"
                        )));
                    }
                }
                ScopeEntry::Policy(_) | ScopeEntry::Note { .. } => {}
            }
        }
    }
    if roles.is_empty() {
        return Err(unsupported(
            "no direct scalar prediction roles were found".into(),
        ));
    }
    let mut theory = "proposal".to_owned();
    for suffix in 2.. {
        if !p.symbol_origins.contains_key(&theory) && !p.roles.contains_key(&theory) {
            break;
        }
        theory = format!("proposal_{suffix}");
    }
    let mut source = format!(
        "import {owner}\n\n-- Replace each ? with your model's prediction.\n-- Add only the parameters, premises and imports your model needs.\n-- If saved as candidate.plumb, run\n-- plumb audit candidate.plumb --theory {theory} --scope {primary} --out result\ntheory {theory} {{\n"
    );
    for (role, (unit, blocks)) in roles {
        source.push_str(&format!(
            "  -- The expected unit is {unit} for {}\n  predict {role} = ?\n",
            blocks.into_iter().collect::<Vec<_>>().join(", ")
        ));
    }
    source.push_str("}\n");
    if !open.is_empty() {
        source.push_str(&format!(
            "\n-- These obligations remain open independently of the predictions.\n-- {}\n",
            open.into_iter().collect::<Vec<_>>().join(", ")
        ));
    }
    Ok(source)
}

/// Only scoped comparisons have independent limits. A joint finding has no implicit cut.
pub(crate) fn declared_limits(
    program: &ElaboratedProgram,
    primary: &str,
) -> BTreeMap<String, String> {
    let p = &program.resolved;
    let mut limits = BTreeMap::new();
    for key in p.scope_closure(primary) {
        let scope = &p.scopes[key];
        for entry in &scope.entries {
            if let ScopeEntry::AuditBlock { name, accept, .. } = &entry.node
                && !accept.is_empty()
            {
                let cuts = accept
                    .iter()
                    .map(|expr| {
                        if plumb_syntax::ast::is_alpha_cut(expr)
                            && let Some(alpha) = scope.alpha()
                        {
                            format!("chi2 calibrated at alpha = {alpha}")
                        } else {
                            expr_text(expr, 0)
                        }
                    })
                    .collect::<Vec<_>>();
                limits.insert(scope.block_id(&name.text), cuts.join(", "));
            }
        }
    }
    limits
}

impl Scope {
    fn read(
        scope: &ResolvedScope,
        module: String,
        obligations: &mut BTreeMap<String, Obligation>,
    ) -> Self {
        let mut result = Scope {
            module,
            shared_scopes: scope.shared_scopes().map(Path::dotted).collect(),
            ..Default::default()
        };
        for entry in &scope.entries {
            if let ScopeEntry::Policy(policy) = &entry.node
                && !matches!(policy, ScopePolicy::ShareWitness(_))
            {
                result.policies.push(policy.text());
                if let ScopePolicy::Allow(paths) = policy {
                    result
                        .allowed_premises
                        .extend(paths.iter().map(Path::dotted));
                }
            }
            let Some(id) = scope.obligation_id(&entry.node) else {
                continue;
            };
            result.obligations.push(id.clone());
            let obligation = obligations.entry(id).or_default();
            match &entry.node {
                ScopeEntry::AuditBlock {
                    observed,
                    accept,
                    replacements,
                    ..
                } => {
                    obligation.declared = observed.iter().map(Path::dotted).collect();
                    obligation.accept = accept.iter().map(|e| expr_text(e, 0)).collect();
                    obligation.replacements =
                        replacements.iter().map(replacement_budget_text).collect();
                }
                ScopeEntry::Open {
                    phenomenon,
                    response,
                    ..
                } => {
                    obligation.open_response = response.as_deref().map(plumb_check::response_path);
                    obligation.phenomenon = Some(phenomenon.value.clone());
                }
                _ => {}
            }
        }
        for (id, deps) in scope.dependencies() {
            let obligation = obligations.entry(id).or_default();
            if obligation.disposition.is_none() {
                for dep in deps.iter().map(Path::dotted) {
                    if !obligation.prerequisites.contains(&dep) {
                        obligation.prerequisites.push(dep);
                    }
                }
            }
        }
        result
    }
}

impl Observation {
    fn premises(&self) -> impl Iterator<Item = &String> {
        self.assuming
            .iter()
            .chain(self.conditioning.iter().flat_map(|c| &c.requires))
    }

    fn read(program: &ElaboratedProgram, name: &str) -> Self {
        let p = &program.resolved;
        let mut roles = BTreeMap::<String, Role>::new();
        let mut add = |role: &str, row: Option<&plumb_syntax::ir::AxesItem>| {
            let Some(decl) = p.roles.get(role) else {
                return;
            };
            let entry = roles.entry(role.to_owned()).or_insert_with(|| Role {
                expected_unit: type_text(&decl.ty),
                coordinates: coordinate_roles(p, decl),
                ..Default::default()
            });
            if let Some(row) = row
                && let Ok(values) = manifest_coordinates(&p.units, row)
            {
                entry
                    .coordinate_axes
                    .extend(values.into_iter().map(|c| c.name));
            }
        };
        match program.observable_shapes.get(name) {
            Some(ObservableShape::Scalar { role, .. }) => add(role, None),
            Some(ObservableShape::Vector { axes, .. }) => {
                if let Some(rows) = program.axes_roles.get(axes)
                    && let Some(LoadedArtifact::Axes(manifest, _)) = program.artifacts.get(axes)
                {
                    for (role, row) in rows.iter().zip(&manifest.items) {
                        if let Some(role) = role {
                            add(role, Some(row));
                        }
                    }
                }
            }
            None => {}
        }
        if let Some(obs) = p.observables.get(name) {
            for (_, _, role) in obs.stages.iter().filter_map(|s| s.node.model_coordinate()) {
                add(&role.dotted(), None);
            }
        }
        let mut conditioning = Vec::new();
        let mut assuming = BTreeSet::new();
        let mut upstream = BTreeSet::new();
        for target in lineage(program, &[name]) {
            let observation = match target {
                Target::Node(Node::Observable(observation)) => observation,
                Target::Node(Node::Obligation(id) | Node::Fit(id)) => {
                    upstream.insert(id);
                    continue;
                }
                Target::FitOutput(fit, _) => {
                    upstream.insert(fit.name.text.clone());
                    continue;
                }
                Target::Premise(_, path) => {
                    assuming.insert(path.dotted());
                    continue;
                }
                _ => continue,
            };
            for stage in &p.observables[&observation].stages {
                match &stage.node {
                    Stage::Conditioned {
                        on,
                        requires,
                        valid_when,
                    } => {
                        conditioning.push(Conditioning {
                            observation: observation.clone(),
                            on: on.text.clone(),
                            requires: requires.iter().map(Path::dotted).collect(),
                            valid_when: valid_when.as_ref().map(|e| expr_text(e, 0)),
                        });
                    }
                    Stage::Noise {
                        assuming: paths, ..
                    }
                    | Stage::NoNoise(paths)
                    | Stage::Assuming(paths) => {
                        assuming.extend(paths.iter().map(Path::dotted));
                    }
                    _ => {}
                }
            }
        }
        let path = Path::named(
            name,
            plumb_syntax::span::Span::new(plumb_syntax::span::FileId(0), 0, 0),
        );
        let symbol = audit_observation(program, &path).symbol;
        Self {
            symbol,
            roles,
            upstream,
            conditioning,
            assuming,
        }
    }
}
