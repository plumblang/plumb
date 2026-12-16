use super::{
    CheckCache, CliError, Out, RunOptions, default_std_root, emit_static_error, require_plumb_file,
};
use plumb::runner::inspection::{CoverageRequest, coverage};
use std::path::PathBuf;

#[derive(clap::Args, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Args {
    /// Candidate module. By default all theories declared here are audited.
    target: PathBuf,
    /// One referee scope, including its shared witnesses.
    #[arg(long)]
    scope: String,
    /// Repeat to choose theories explicitly.
    #[arg(long = "theory", value_name = "NAME")]
    #[serde(default)]
    theories: Vec<String>,
    /// Filter the index after all the scope's obligations have been checked.
    #[arg(long)]
    observation: Option<String>,
    /// Compare a scalar future role for two surviving theories without observing it.
    #[arg(long, value_name = "ROLE")]
    forecast: Option<String>,
    /// Subtract a second scalar role in the same unit, including its shared shifts.
    #[arg(long, value_name = "ROLE", requires = "forecast")]
    minus: Option<String>,
    /// Find scalar measurements that could separate surviving explanations.
    #[arg(long, conflicts_with = "forecast")]
    #[serde(default)]
    suggest: bool,
    /// One-sided false-positive rate for each proposed Gaussian test.
    #[arg(long, requires_all = ["suggest", "power"])]
    size: Option<String>,
    /// Desired power for each proposed Gaussian test.
    #[arg(long, requires_all = ["suggest", "size"])]
    power: Option<String>,
    /// Local standard library.
    #[arg(long)]
    std: Option<PathBuf>,
    /// Require workspace inputs to match plumb.lock.
    #[arg(long)]
    #[serde(default)]
    locked: bool,
    /// Disable the private evaluation cache.
    #[arg(long)]
    #[serde(default)]
    pub no_cache: bool,
    #[arg(skip)]
    #[serde(default)]
    offline: bool,
}

pub fn command(
    args: Args,
    json: bool,
    offline: bool,
    out: &mut Out,
    cache: &mut CheckCache,
) -> Result<(), CliError> {
    let std = args.std.or_else(default_std_root);
    let options = RunOptions {
        std_root: std.as_deref(),
        cache: !args.no_cache,
        locked: args.locked,
        offline: offline || args.offline,
        ..Default::default()
    };
    let report = require_plumb_file(&args.target)
        .and_then(|_| {
            if args.minus.is_some() && args.forecast.is_none() {
                return Err(plumb::runner::RunnerError::Validation(
                    "minus requires forecast".into(),
                ));
            }
            let request = match (
                args.suggest,
                args.forecast.as_deref(),
                args.size.as_deref(),
                args.power.as_deref(),
            ) {
                (false, None, None, None) => CoverageRequest::Index,
                (false, Some(role), None, None) => CoverageRequest::Forecast {
                    role,
                    minus: args.minus.as_deref(),
                },
                (true, None, None, None) => CoverageRequest::Suggest { size_power: None },
                (true, None, Some(size), Some(power)) => CoverageRequest::Suggest {
                    size_power: Some((size, power)),
                },
                _ => return Err(plumb::runner::RunnerError::Validation(
                    "use either forecast or suggest. Supply size and power together with suggest"
                        .into(),
                )),
            };
            coverage(
                &args.target,
                &args.scope,
                &args.theories,
                args.observation.as_deref(),
                request,
                options,
                cache,
            )
        })
        .map_err(|err| emit_static_error(json, None, err, Some(&args.target), false, out))?;
    if json {
        return out.json(&report);
    }
    println!("Scope  {}  inputs={}", report.scope, report.snapshot_sha256);
    for (name, trial) in &report.theories {
        let audit = trial.body.audit_summary.as_ref().expect("checked audit");
        println!(
            "  {name}  {}  {}  {}",
            audit.status.as_str(),
            audit.empirical.as_str(),
            audit.coverage.as_str()
        );
        for warning in &trial.warnings {
            println!("    Warning  {warning}");
        }
        for goal in &trial.requirements.open_goals {
            println!("    {}  {}", goal.id, goal.summary);
        }
        for (id, finding) in &trial.body.findings {
            if let Some(core) = finding
                .measures
                .get("conflict_core")
                .and_then(|m| m.as_str())
            {
                println!("    {id}  conflict core  {core}");
            }
        }
        if let Some(review) = &trial.revision {
            render_revision(review);
        }
    }
    if let Some(search) = &report.suggestions {
        render_suggestions(search, &report.scope);
    }
    if let Some(f) = &report.forecast {
        use plumb::evaluate::compare::forecast::Comparison;
        println!(
            "\nForecast  {}{}",
            f.role,
            f.minus
                .as_ref()
                .map(|r| format!(" - {r}"))
                .unwrap_or_default()
        );
        for (t, p) in &f.predictions {
            println!("  {t}  {} {} including declared shifts", p.outer, p.unit);
        }
        for (block, reason) in &f.evidence_mismatches {
            println!("  Different evidence  {block}  {reason}");
        }
        for (t, reason) in &f.unavailable {
            println!("  {t}  unavailable  {reason}");
        }
        match &f.comparison {
            Comparison::Separated { higher, gap_lower } => {
                println!("  Separated  {higher} higher by at least {gap_lower}")
            }
            Comparison::Overlap { value, .. } => println!("  Overlap  common value {value}"),
            Comparison::Unresolved { reason } => println!("  Unresolved  {reason}"),
        }
        println!(
            "  Conditional on the models and their premises. Independence and power are separate checks."
        );
    }
    println!("\nObservation index. Results apply to whole blocks.");
    for (symbol, theories) in &report.observations {
        println!("  {symbol}");
        for (theory, blocks) in theories {
            if blocks.is_empty() {
                println!("    {theory}  absent from this audit");
            }
            for b in blocks {
                let joint = if b.joint_excluded {
                    "  excluded from joint fit"
                } else {
                    ""
                };
                let core = match b.primary_core_member {
                    Some(true) => "  in primary core",
                    Some(false) => "  outside primary core",
                    None => "",
                };
                println!("    {theory}  {}  {}{joint}{core}", b.id, b.block_result);
            }
        }
    }
    Ok(())
}
fn render_revision(review: &plumb::evaluate::compare::revision::Revision) {
    let join = |names: &std::collections::BTreeSet<String>| {
        names
            .iter()
            .map(String::as_str)
            .collect::<Vec<_>>()
            .join(", ")
    };
    for (id, reason) in &review.untraced_conflicts {
        println!("    No change proposed for {id}  {reason}");
    }
    if !review.incomplete_core_search.is_empty() {
        println!(
            "    Conflict search incomplete  {}",
            join(&review.incomplete_core_search)
        );
    }
    if review.alternatives.is_empty() {
        return;
    }
    println!("    With the rules and observations fixed, revisit one of these sets of predictions");
    for (i, names) in review.alternatives.iter().enumerate() {
        println!("      {}. {}", i + 1, names.join(" + "));
    }
    if review.alternatives_limited {
        println!("      Search limited. Other sets may exist.");
    }
    for (role, usage) in &review.predictions {
        println!(
            "      {role} supplied by {}  recheck {}",
            join(&usage.supplied_by),
            join(&usage.recheck)
        );
    }
    println!(
        "    These inputs reach the reported conflicts. Audit the full scope again after any change."
    );
}

fn render_suggestions(
    search: &plumb::evaluate::compare::forecast::suggest::Suggestions,
    scope: &str,
) {
    use super::forecast::number;
    use plumb::evaluate::compare::forecast::Comparison;
    let count = |n: usize, noun: &str| format!("{n} {noun}{}", if n == 1 { "" } else { "s" });
    println!(
        "\nMeasurement search  {}, {}, {}",
        count(search.roles.len(), "role"),
        count(search.differences.len(), "difference"),
        count(search.comparable_pairs.len(), "comparable pair")
    );
    if search.difference_search_limited {
        println!(
            "  Paired search stopped after {} differences. Other controls may exist.",
            search.differences.len()
        );
    }
    if let Some(target) = &search.gaussian {
        println!(
            "  One-sided Gaussian test per pair  size {}  power {}",
            number(&target.size),
            number(&target.power)
        );
    }
    for (name, reason) in &search.excluded {
        println!("  Excluded  {name}  {reason}");
    }
    for name in &search.study_limits_exceeded {
        println!(
            "  Study limits exceeded  {name}  Admission is separate from the empirical check."
        );
    }
    for difference in &search.different_evidence {
        let [a, b] = &difference.theories;
        for (id, why) in &difference.blocks {
            println!("  Different evidence  {a} vs {b}  {id}  {why}");
        }
    }
    if search.shortlist.is_empty() {
        println!("  No certified separation found.");
    }
    for (i, item) in search.shortlist.iter().enumerate() {
        let row = search
            .roles
            .get(&item.role)
            .unwrap_or_else(|| &search.differences[&item.role]);
        println!(
            "  {}. {}  ·  {}  ({})",
            i + 1,
            item.role,
            row.next.replace('_', " "),
            count(item.additional_pairs.len(), "additional pair")
        );
        if !row.description.is_empty() {
            println!("     {}", row.description);
        }
        if let Some(target) = &row.study_target {
            println!("     Study  forecast {target} against {scope}");
        }
    }
    for [a, b] in &search.unseparated_pairs {
        println!("  No separating measurement found  {a} vs {b}");
    }
    for (id, r) in &search.open_responses {
        println!(
            "  Open {} response  {id}  ({}) -> {}  {}",
            r.kind.as_str(),
            r.inputs.iter().cloned().collect::<Vec<_>>().join(", "),
            r.output,
            r.question
        );
        for premise in &r.requires {
            println!("    Requires  {premise}");
        }
    }
    for (role, row) in search.roles.iter().chain(&search.differences) {
        println!("\n  {role}  ({})  {}", row.unit, row.next.replace('_', " "));
        for id in &row.open_responses {
            println!("    Connected question  {id}");
        }
        for obs in &row.observations {
            println!("    Observation  {obs}");
        }
        if row.components.is_some() {
            for (name, prediction) in &row.predictions {
                if let Some(form) = &prediction.affine {
                    for (parameter, loading) in &form.coefficients {
                        if let Some([left, right]) = &loading.component_loadings {
                            println!(
                                "    {name}  parameter {parameter} loading  ({left}) - ({right}) = {}",
                                loading.coefficient
                            );
                        }
                    }
                }
                for (source, bias) in &prediction.biases {
                    if let Some([left, right]) = &bias.component_loadings {
                        println!(
                            "    {name}  {source} loading  ({left}) - ({right}) = {}",
                            bias.coefficient
                        );
                    }
                }
            }
        }
        for (name, why) in &row.unavailable {
            println!("    {name}  unavailable  {why}");
        }
        for item in &row.comparisons {
            let [a, b] = &item.theories;
            let pair = format!("{a} vs {b}");
            match &item.comparison {
                Comparison::Separated { higher, gap_lower } => {
                    println!(
                        "    {pair}  separated  {higher} higher by at least {} {}",
                        number(gap_lower),
                        row.unit
                    );
                }
                Comparison::Overlap { value, .. } => println!(
                    "    {pair}  overlap  common value {} {}",
                    number(value),
                    row.unit
                ),
                Comparison::Unresolved { reason } => println!("    {pair}  unresolved  {reason}"),
            }
            if let Some(s) = &item.sensitivity {
                println!(
                    "      Extra bias per model at envelope contact  {} {}",
                    number(&s.extra_bias_contact_per_model),
                    row.unit
                );
                if let Some(se) = &s.sufficient_standard_error {
                    println!(
                        "      Sufficient standard error with no extra bias  {} {}",
                        number(se),
                        row.unit
                    );
                }
            }
        }
    }
    println!(
        "\nConditional suggestions only. Check assumptions, feasibility and sample independence with a separate study."
    );
}
