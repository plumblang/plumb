use super::{
    CliError, Inspection, Out, default_std_root, emit_static_error, load_receipt, render_diag,
};
use plumb::domain::{Disposition, Receipt};
use plumb::report::{format_finding_line, render_axioms, render_goals, render_trace};
use plumb::runner::inspection::{Explanation, Requirements, explain, scope_requirements};
use plumb::runner::modules::CheckCache;
use plumb::runner::{CheckRun, RunnerError};
use std::path::{Path, PathBuf};

pub(super) fn is_module(target: &Path) -> bool {
    target.extension().is_some_and(|ext| ext == "plumb")
}

impl Inspection {
    pub(super) fn scope_only(&self) -> Result<&str, &'static str> {
        self.scope
            .as_deref()
            .filter(|_| self.case.is_none() && self.theory.is_none())
            .ok_or("supply a .plumb file or use --scope alone to inspect a frozen referee")
    }

    pub(super) fn validate(&self, target: &Path, why: bool) -> Result<(), &'static str> {
        if self.case.is_some() && (self.theory.is_some() || self.scope.is_some()) {
            return Err("a named audit supplies its own theory and scope");
        }
        if why
            && !is_module(target)
            && (self.case.is_some()
                || self.theory.is_some()
                || self.scope.is_some()
                || self.std.is_some()
                || self.locked
                || self.no_cache)
        {
            return Err(
                "a receipt already records its inputs. Use only its path and --obligation, or supply a .plumb file for a live run",
            );
        }
        Ok(())
    }
}

fn warnings(checked: &CheckRun) {
    for d in &checked.report.diagnostics {
        eprint!("{}", render_diag(d, &checked.sources));
    }
}

pub(super) fn requirements(
    json: bool,
    target: Option<PathBuf>,
    template: bool,
    inspection: Inspection,
    sink: &mut Out,
    cache: &mut CheckCache,
) -> Result<(), CliError> {
    let target = target.as_deref();
    let mut on_error = |error| emit_static_error(json, None, error, target, false, sink);
    let report = if let Some(target) = target {
        let mut requirements = Requirements::default();
        let checked = inspection
            .run_with(target, cache, Some(&mut requirements))
            .map_err(&mut on_error)?;
        if !json {
            warnings(&checked);
        }
        requirements
    } else {
        let scope = inspection
            .scope_only()
            .map_err(|s| on_error(RunnerError::Validation(s.into())))?;
        let std = inspection.std.clone().or_else(default_std_root);
        let mut options = inspection.options(std.as_deref());
        if template {
            options.cache = false;
        }
        scope_requirements(scope, options, cache, template).map_err(&mut on_error)?
    };
    if template {
        print!("{}", report.template().map_err(on_error)?);
        return Ok(());
    }
    if json {
        return sink.json(&report);
    }
    print_requirements(&report);
    Ok(())
}

pub(super) fn why(
    json: bool,
    target: PathBuf,
    obligation: &str,
    inspection: Inspection,
    sink: &mut Out,
    cache: &mut CheckCache,
) -> Result<(), CliError> {
    let mut on_error = |error| emit_static_error(json, None, error, Some(&target), false, sink);
    inspection
        .validate(&target, true)
        .map_err(|s| on_error(RunnerError::Validation(s.into())))?;
    let receipt = if is_module(&target) {
        let checked = inspection.run(&target, cache).map_err(&mut on_error)?;
        if !json {
            warnings(&checked);
        }
        checked.receipt
    } else {
        load_receipt(&target).map_err(&mut on_error)?
    };
    let why = explain(&receipt, obligation).map_err(on_error)?;
    if json {
        return sink.json(&why);
    }
    print_explanation(&receipt, &why);
    Ok(())
}

fn joined(names: &std::collections::BTreeSet<String>) -> String {
    names
        .iter()
        .map(String::as_str)
        .collect::<Vec<_>>()
        .join(", ")
}

fn print_requirements(report: &Requirements) {
    print!("plumb requirements");
    if let Some(target) = &report.provenance.target {
        print!("  {target}");
    }
    if let Some(scope) = &report.scope_id {
        print!("  scope={scope}");
    }
    if let Some(theory) = &report.theory {
        print!("  theory={theory}");
    }
    if let Some(case) = &report.experiment {
        print!("  case={}", case.name);
    }
    if let Some(status) = report.status {
        print!("  status={}", status.as_str());
    }
    println!();
    for (name, value) in &report.fixed_parameters {
        println!("  fixed {name} = {value}");
    }
    if report.coverage.is_none() {
        println!("Scope declarations only. No candidate was evaluated.");
    }
    for (name, scope) in &report.scopes {
        println!("\nScope {name}  ({})", scope.module);
        if !scope.shared_scopes.is_empty() {
            println!("  share witness with {}", scope.shared_scopes.join(", "));
        }
        for policy in &scope.policies {
            println!("  {policy}");
        }
        if !scope.obligations.is_empty() {
            println!("  obligations  {}", scope.obligations.join(", "));
        }
    }
    println!("\nObligations ({})", report.obligations.len());
    for (id, obligation) in &report.obligations {
        let state = obligation
            .disposition
            .as_ref()
            .map_or("declared", Disposition::class_key);
        println!("  {id}  [{state}]");
        if let Some(Disposition::Blocked { reason, detail, .. }) = &obligation.disposition {
            println!("    {}  {detail}", reason.as_str());
        }
        if let Some(text) = &obligation.phenomenon {
            println!("    open  {text}");
        }
        if let Some(response) = &obligation.open_response {
            println!("    {}", response.text());
        }
        if !obligation.prerequisites.is_empty() {
            println!("    prerequisites  {}", obligation.prerequisites.join(", "));
        }
        if !obligation.declared.is_empty() {
            println!("    declared  {}", obligation.declared.join(", "));
        }
        for cut in &obligation.accept {
            println!("    accept {cut}");
        }
        for replacement in &obligation.replacements {
            println!("    {replacement}");
        }
        if let Some(route) = &obligation.supersession {
            println!("    supersession  {route}");
        }
        if !obligation.observed.is_empty() && obligation.observed != obligation.declared {
            println!("    observed  {}", obligation.observed.join(", "));
        }
        if !obligation.required_roles.is_empty() {
            println!(
                "    prediction roles  {}",
                joined(&obligation.required_roles)
            );
        }
        if !obligation.premises.is_empty() {
            println!("    premises  {}", joined(&obligation.premises));
        }
        if let Some(bridge) = &obligation.bridge_id {
            println!("    bridge  {bridge}");
        }
    }
    if let Some(coverage) = &report.coverage
        && !coverage.joint_excluded.is_empty()
    {
        println!(
            "Excluded from joint coverage  {}",
            coverage.joint_excluded.join(", ")
        );
    }
    if !report.observations.is_empty() {
        println!("\nObservations and roles");
    }
    for (name, observation) in &report.observations {
        println!("  {name}  ({})", observation.symbol);
        for id in &observation.upstream {
            println!("    from {id}");
        }
        for (role, data) in &observation.roles {
            print!("    {role}  {}", data.expected_unit);
            if !data.coordinates.is_empty() {
                let signature = data
                    .coordinates
                    .iter()
                    .map(|c| format!("{}: {} [{}]", c.name, c.role, c.expected_unit))
                    .collect::<Vec<_>>()
                    .join(", ");
                print!("  over ({signature})");
            } else if !data.coordinate_axes.is_empty() {
                print!("  over ({})", joined(&data.coordinate_axes));
            }
            println!();
        }
        for c in &observation.conditioning {
            print!(
                "    {} conditioned on {} requires {}",
                c.observation,
                c.on,
                c.requires.join(", ")
            );
            if let Some(predicate) = &c.valid_when {
                print!(" valid when {predicate}");
            }
            println!();
        }
        for premise in &observation.assuming {
            println!("    assuming {premise}");
        }
    }
    if let Some(axioms) = &report.axioms {
        println!();
        print!("{}", render_goals(&report.open_goals));
        print!("{}", render_axioms(axioms));
    } else if !report.premises.is_empty() {
        println!("\nDeclared premises");
        for (name, premise) in &report.premises {
            println!(
                "  {name}  [{}]  {}",
                premise.kind.label(),
                premise.statement
            );
        }
    }
}

fn print_explanation(receipt: &Receipt, why: &Explanation<'_>) {
    let f = why.finding;
    println!(
        "plumb why  {}  {}",
        receipt.envelope.target, receipt.envelope.attempt_id
    );
    if let Some(scope) = why.scope_id {
        print!("  scope={scope}");
        if let Some(status) = why.status {
            print!("  audit={}", status.as_str());
        }
        println!();
    }
    if let Some(case) = why.experiment {
        println!("  case={}  theory={}", case.name, case.theory);
    }
    for (name, value) in &why.fixed_parameters {
        println!("  fixed {name} = {value}");
    }
    print!("{}", format_finding_line(f));
    println!("{}", why.meaning);
    if why.joint_excluded {
        println!("This block was excluded from joint coverage.");
    }
    if let Some(checker) = &f.checker_id {
        println!("Checker  {checker}");
    }
    if let Some(bridge) = &f.bridge_id {
        println!("Bridge  {bridge}");
    }
    for obs in &f.observed {
        println!("Observation  {}  ({})", obs.name, obs.symbol);
        for origin in obs
            .lineage
            .origins
            .iter()
            .chain(&obs.lineage.tags)
            .chain(&obs.lineage.fits)
            .chain(&obs.lineage.definitions)
            .chain(&obs.lineage.prediction_inputs)
            .chain(&obs.lineage.conventions)
        {
            println!("  from {origin}");
        }
        for source in obs
            .lineage
            .tables
            .keys()
            .chain(obs.lineage.releases.keys())
            .chain(obs.lineage.objects.keys())
        {
            println!("  data {source}");
        }
        for selection in &obs.lineage.selections {
            println!("  {}  {}", selection.observable, selection.predicate);
        }
    }
    for (key, value) in &f.measures {
        println!("  {key} = {value}");
    }
    for prerequisite in &why.upstream {
        println!("Upstream");
        print!("{}", format_finding_line(prerequisite));
    }
    for goal in &why.open_goals {
        println!("  {}  {}", goal.kind.as_str(), goal.summary);
    }
    println!("Next check  {}", why.next_check);
    print!("{}", render_trace(receipt, Some(&f.obligation_id)));
}
