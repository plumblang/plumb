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
    /// Save the study, sources, both audit receipts and the commitment in a new directory.
    #[arg(long)]
    #[serde(skip)]
    pub out: Option<PathBuf>,
    /// Match a previously recorded commitment before reading any outcome.
    #[arg(long, value_name = "SHA256", conflicts_with = "out")]
    verify: Option<String>,
    /// Score separate CSV outcomes after successful verification.
    #[arg(long, value_name = "CSV", requires = "verify")]
    outcomes: Option<PathBuf>,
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
    let mut report = require_plumb_file(&args.target)
        .and_then(|_| require_plumb_file(&args.study))
        .and_then(|_| run(&args.target, &args.study, options, cache))
        .map_err(|e| emit_static_error(json, None, e, Some(&args.target), false, out))?;
    if let Some(expected) = &args.verify {
        report
            .verify(expected, args.outcomes.as_deref())
            .map_err(|e| emit_static_error(json, None, e, Some(&args.study), false, out))?;
    } else if args.outcomes.is_some() {
        return Err(emit_static_error(
            json,
            None,
            super::RunnerError::Validation(
                "scoring requires a previously recorded commitment in verify".into(),
            ),
            Some(&args.study),
            false,
            out,
        ));
    }
    if let Some(dir) = args.out.as_deref() {
        report
            .save(dir)
            .map_err(|e| emit_static_error(json, None, e, Some(dir), false, out))?;
    }
    if json {
        return out.json(&report);
    }
    if let Some(commitment) = &report.commitment_sha256 {
        println!("Commitment  {commitment}");
        if let Some(dir) = args.out {
            println!("  Saved  {}", dir.display());
        }
    }
    if report.verified {
        println!(
            "  Verified against supplied digest. Prior knowledge and commitment date cannot be established locally."
        );
    }
    if let Some(score) = &report.score {
        println!(
            "  Observed statistic  {} {}   {}",
            number(&score.statistic),
            score.unit,
            score.decision
        );
        for (model, within) in &score.within_prediction_region {
            let relation = if *within { "inside" } else { "outside" };
            println!("  {model}  {relation} the prediction region");
        }
    }
    let study = &report.design.study;
    let design = study.forecast.as_ref().expect("checked study");
    println!(
        "Forecast  {}   {}{}   {} against {}",
        study.name,
        design.role,
        design
            .minus
            .as_ref()
            .map(|r| format!(" - {r}"))
            .unwrap_or_default(),
        design.alternative,
        design.null
    );
    println!(
        "  Sample  {}   {} rows   {}",
        design.release,
        design.rows.len(),
        report.sample.status
    );
    println!("  Selection  {}", design.selection);
    if !design.constraints.is_empty() {
        println!(
            "  Weights under {} declared equalities  {}",
            design.constraints.len(),
            design.weight_check.replace('_', " ")
        );
    }
    if let Some(power) = report.power {
        println!("  Design  {}", power.verdict);
        println!(
            "  Additional bias per model  {} {}",
            number(&power.per_model_allowance),
            design.unit
        );
        if let Some(limits) = &power.row_bias_limits {
            println!(
                "  Mean ranges touch at per-row bias  {} {}",
                number(&limits.contact),
                design.unit
            );
            if let Some(bias) = &limits.sufficient {
                let relation = if limits.inclusive { "at most" } else { "below" };
                println!(
                    "  For the requested power, per-row bias {relation} {} {} suffices",
                    number(bias),
                    design.unit
                );
            }
        }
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
        for (block, reason) in &f.evidence_mismatches {
            println!("  Different evidence  {block}  {reason}");
        }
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
