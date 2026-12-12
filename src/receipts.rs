use super::{CliError, Out, emit_static_error};
use clap::Args;
use plumb::evaluate::diff::{Change, ReceiptDiff};
use plumb::report::render_compare_verdicts;
use plumb::runner::{
    ReplayOptions, ReplayStatus, default_std_root, run_compare, run_diff, run_replay,
};
use serde::Deserialize;
use std::path::PathBuf;

#[derive(Args, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Compare {
    /// Left receipt.json or attempt directory.
    left: PathBuf,
    /// Right receipt.json or attempt directory.
    right: PathBuf,
}

pub(super) fn compare(json: bool, args: Compare, out: &mut Out) -> Result<(), CliError> {
    let verdicts = run_compare(&args.left, &args.right)
        .map_err(|error| emit_static_error(json, None, error, None, false, out))?;
    if json {
        return out.json(&verdicts);
    }
    print!("{}", render_compare_verdicts(&verdicts));
    Ok(())
}

#[derive(Args, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Diff {
    /// Earlier receipt.json or attempt directory.
    #[arg(value_name = "OLD_RECEIPT")]
    old: PathBuf,
    /// Later receipt.json or attempt directory.
    #[arg(value_name = "NEW_RECEIPT")]
    new: PathBuf,
}

pub(super) fn diff(json: bool, args: Diff, out: &mut Out) -> Result<(), CliError> {
    let result = run_diff(&args.old, &args.new)
        .map_err(|error| emit_static_error(json, None, error, None, false, out))?;
    if json {
        return out.json(&result);
    }
    println!("plumb diff");
    show_diff(&result);
    Ok(())
}

fn show_diff(diff: &ReceiptDiff) {
    show_changes("Scientific changes", &diff.scientific);
    show_changes("Study policy", &diff.policy);
    show_changes("Provenance", &diff.provenance);
    show_changes("Packaging, time and cache", &diff.packaging);
    if !diff.comparison_refusals.is_empty() {
        println!("Comparison refusals for affected checks");
        print!("{}", render_compare_verdicts(&diff.comparison_refusals));
    }
    println!("Use `plumb compare` to establish comparability.");
}

fn show_changes(heading: &str, changes: &[Change]) {
    println!("{heading} ({})", changes.len());
    for change in changes {
        let path = change.path.escape_debug();
        let area = change.area;
        match (&change.old, &change.new) {
            (Some(old), Some(new)) => println!("  {area}  {path}  {old} -> {new}"),
            (Some(old), None) => println!("  {area}  {path}  removed {old}"),
            (None, Some(new)) => println!("  {area}  {path}  added {new}"),
            (None, None) => unreachable!("a change has at least one side"),
        }
    }
}

#[derive(Args, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Replay {
    /// Archived receipt.json or attempt directory.
    receipt: PathBuf,
    /// Original .plumb file in a relocated locked workspace.
    #[arg(long, value_name = "FILE")]
    target: Option<PathBuf>,
    /// Local standard library for a study checked against a custom std lock.
    #[arg(long, value_name = "DIR")]
    std: Option<PathBuf>,
    /// Original external audit witness, checked against its recorded SHA-256.
    #[arg(long, value_name = "FILE")]
    witness: Option<PathBuf>,
    /// Original external fixed coordinates, checked against their recorded SHA-256.
    #[arg(long, value_name = "FILE")]
    fix: Option<PathBuf>,
}

pub(super) fn replay(json: bool, args: Replay, out: &mut Out) -> Result<(), CliError> {
    let std = args.std.or_else(default_std_root);
    let options = ReplayOptions {
        target: args.target.as_deref(),
        std_root: std.as_deref(),
        witness: args.witness.as_deref(),
        fix: args.fix.as_deref(),
    };
    let result = run_replay(&args.receipt, options)
        .map_err(|error| emit_static_error(json, None, error, None, false, out))?;
    if json {
        out.json(&result)?;
    } else {
        let case = result
            .case
            .as_ref()
            .map(|name| format!(" --case {name}"))
            .unwrap_or_default();
        println!("plumb replay  {}{case}", result.target.escape_debug());
        match result.status {
            ReplayStatus::Reproduced => println!(
                "Reproduced offline with matching compiler, locks, inputs and body SHA-256 {}",
                result.actual_body_sha256
            ),
            ReplayStatus::Mismatch => {
                println!(
                    "Body SHA-256 mismatch  {} -> {}",
                    result.expected_body_sha256, result.actual_body_sha256
                );
                show_changes("Scientific changes", &result.scientific);
                show_changes("Study policy", &result.policy);
                show_changes("Provenance", &result.provenance);
            }
        }
    }
    match result.status {
        ReplayStatus::Reproduced => Ok(()),
        ReplayStatus::Mismatch => Err(CliError::Rendered(1, String::new())),
    }
}
