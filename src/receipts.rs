use super::{CliError, Out, emit_static_error};
use clap::Args;
use plumb::evaluate::diff::{Change, ReceiptDiff};
use plumb::report::render_compare_verdicts;
use plumb::runner::run_diff;
use serde::Deserialize;
use std::path::PathBuf;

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
