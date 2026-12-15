use super::{
    CheckCache, CliError, Out, RunOptions, default_std_root, emit_static_error, require_plumb_file,
};
use plumb::runner::inspection::coverage;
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
            coverage(
                &args.target,
                &args.scope,
                &args.theories,
                args.observation.as_deref(),
                args.forecast.as_deref(),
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
    }
    if let Some(f) = &report.forecast {
        use plumb::evaluate::compare::forecast::Comparison;
        println!("\nForecast  {}", f.role);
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
