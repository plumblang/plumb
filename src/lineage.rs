use super::{CliError, Out, emit_static_error, print_json};
use plumb::check::lineage::{ControlRelation, FitRelation};
use plumb::runner::lineage::run_lineage;
use std::path::PathBuf;

#[derive(clap::Args)]
pub(super) struct Args {
    /// Standalone .plumb study containing the reviewed dataset identities.
    study: PathBuf,
    /// Completed scope audit receipt.
    #[arg(long)]
    receipt: PathBuf,
    /// Completed reference audit receipt, which can use another scope.
    #[arg(long)]
    control: Option<PathBuf>,
    /// Published fit identifier declared in the study. Omit for an unpublished point.
    #[arg(long)]
    fit: Option<String>,
}

pub(super) fn run(args: Args, json: bool) -> Result<(), CliError> {
    let report = run_lineage(
        &args.study,
        &args.receipt,
        args.control.as_deref(),
        args.fit.as_deref(),
    )
    .map_err(|e| emit_static_error(json, None, e, None, false, &mut Out::Stdout))?;
    if json {
        return print_json(&report);
    }
    let analysis = report.analysis;
    println!(
        "Study {}   audit {}   attributed cores {}",
        analysis.study,
        analysis.audit_status.as_str(),
        analysis.conflict_lineage.len()
    );
    if let (Some(id), Some(pin)) = (analysis.fit_id, analysis.fit_source) {
        println!("Published fit {id}   {pin}");
    }
    for core in analysis.conflict_lineage {
        let fit = match core.fit_relation {
            FitRelation::NoPublishedPoint => "no published point",
            FitRelation::SharesFitInputs => "shares fit inputs",
            FitRelation::OutsideFit => "outside fit",
            FitRelation::Unknown => "fit overlap unknown",
        };
        let control = match core.control_relation {
            ControlRelation::ControlTension => "control tension",
            ControlRelation::SharesControlData => "shares control data",
            ControlRelation::OutsideControl => "outside control",
            ControlRelation::Unknown => "control overlap unknown",
        };
        println!(
            "  {}   {fit}   {control}",
            core.observations.into_iter().collect::<Vec<_>>().join(", ")
        );
    }
    Ok(())
}
