use super::inspection::{Coverage, coverage};
use super::lineage::{Inventory, inventory};
use super::{RunOptions, RunnerError, modules::CheckCache};
use plumb_check::lineage::SampleReview;
use plumb_evaluate::compare::forecast::power::Power;
use serde::Serialize;
use std::path::Path;

#[derive(Serialize)]
pub struct Prospective {
    pub design: Inventory,
    pub sample: SampleReview,
    pub power: Option<Power>,
    pub coverage: Coverage,
}

pub fn run(
    target: &Path,
    study: &Path,
    options: RunOptions<'_>,
    cache: &mut CheckCache,
) -> Result<Prospective, RunnerError> {
    let design = inventory(study)?;
    let plan = design.study.forecast.as_ref().ok_or_else(|| {
        RunnerError::Validation("the study needs a `forecast` declaration".into())
    })?;
    let coverage = coverage(
        target,
        &plan.scope,
        &[plan.null.clone(), plan.alternative.clone()],
        None,
        Some(&plan.role),
        options,
        cache,
    )?;
    let sample = design.study.sample_review(
        plan,
        coverage
            .theories
            .values()
            .flat_map(|trial| trial.findings.values()),
        coverage
            .forecast
            .iter()
            .flat_map(|f| f.predictions.values())
            .flat_map(|p| &p.inputs),
    );
    let power = coverage
        .forecast
        .as_ref()
        .filter(|f| f.unavailable.is_empty())
        .map(|f| plan.assess(&f.predictions))
        .transpose()
        .map_err(RunnerError::Validation)?;
    Ok(Prospective {
        design,
        sample,
        power,
        coverage,
    })
}
