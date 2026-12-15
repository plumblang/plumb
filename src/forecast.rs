use super::{
    CheckCache, CliError, Out, RunOptions, default_std_root, emit_static_error, require_plumb_file,
};
use plumb::runner::forecast::run;
use std::path::PathBuf;

#[derive(clap::Args, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Args {
    /// Candidate .plumb module containing the two explanations.
    target: PathBuf,
    /// Standalone .plumb study identifying the sample, statistic and test.
    #[arg(long)]
    study: PathBuf,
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

// Terminal preview only. Decisions and JSON always use the full rational.
pub(super) fn number(raw: &str) -> String {
    use plumb::evaluate::num::{q_from_str, q_int};
    let Some(value) = q_from_str(raw) else {
        return raw.into();
    };
    let scaled = value * q_int(1_000_000_000_000);
    let text = scaled.to_integer().to_string();
    if text == "0" && !scaled.is_integer() {
        return raw.into();
    }
    let sign = if text.starts_with('-') { "-" } else { "" };
    let digits = format!("{:0>13}", text.trim_start_matches('-'));
    let (integer, decimal) = digits.split_at(digits.len() - 12);
    let marker = if scaled.is_integer() { "" } else { "≈ " };
    let preview = format!("{marker}{sign}{integer}.{decimal}");
    preview
        .trim_end_matches('0')
        .trim_end_matches('.')
        .to_string()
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
        locked: args.locked,
        cache: !args.no_cache,
        offline: offline || args.offline,
        ..Default::default()
    };
    let report = require_plumb_file(&args.target)
        .and_then(|_| require_plumb_file(&args.study))
        .and_then(|_| run(&args.target, &args.study, options, cache))
        .map_err(|e| emit_static_error(json, None, e, Some(&args.target), false, out))?;
    if json {
        return out.json(&report);
    }
    let study = &report.design.study;
    let design = study.forecast.as_ref().expect("checked study");
    println!(
        "Forecast  {}   {}   {} against {}",
        study.name, design.role, design.alternative, design.null
    );
    println!(
        "  Sample  {}   {} rows   {}",
        design.release,
        design.rows.len(),
        report.sample.status
    );
    println!("  Selection  {}", design.selection);
    if let Some(power) = report.power {
        println!("  Design  {}", power.verdict);
        println!(
            "  Additional bias per model  {} {}",
            number(&power.per_model_allowance),
            design.unit
        );
        for (name, range) in &power.adjusted {
            println!(
                "  {name}  [{}, {}] {}",
                number(&range.lo),
                number(&range.hi),
                design.unit
            );
        }
        if let plumb::evaluate::compare::forecast::Comparison::Separated { gap_lower, .. } =
            &power.comparison
        {
            println!("  Guaranteed gap  {} {}", number(gap_lower), design.unit);
        }
        if let Some(test) = power.test {
            println!(
                "  Power lower bound  {}   size limit  {}",
                number(&test.power_lower),
                number(&design.size.to_string())
            );
            println!(
                "  Reject {} if {} {} {}",
                design.null,
                test.reject_null_if.replace('_', " "),
                number(&test.threshold),
                design.unit
            );
            println!(
                "  Sufficient repeats at proposed precision  {}",
                test.sufficient_repeats
            );
            if let Some(sigma) = &test.sufficient_sigma {
                println!(
                    "  Sufficient per-row standard deviation  {} {}",
                    number(sigma),
                    design.unit
                );
            }
        }
    } else if let Some(f) = report.coverage.forecast {
        for (name, reason) in f.unavailable {
            println!("  {name}  unavailable  {reason}");
        }
    }
    println!("  Use --json for exact limits.");
    println!(
        "  Conditional on the stated noise, selection and response assumptions. Feasibility and independence require separate evidence."
    );
    Ok(())
}
