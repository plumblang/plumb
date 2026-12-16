//! Read-only projections of a resolved referee and the evidence of a single run.
mod coverage;
mod requirements;
pub use coverage::{Coverage, CoverageRequest, Forecast, coverage};
mod why;

use super::modules::CheckCache;
use super::{AuditSelection, CheckRun, RunOptions, RunnerError, audit_in, check_in, experiment_in};
use plumb_domain::Receipt;
use serde::Serialize;
use std::path::Path;

pub(super) use requirements::declared_limits;
pub use requirements::{Requirements, scope_requirements};
pub use why::{Explanation, explain};

#[derive(Debug, Default, Serialize)]
pub struct Provenance {
    pub target: Option<String>,
    pub plumb_version: String,
    pub std_lock_sha256: String,
    pub inputs_sha256: String,
    pub ir_sha256: String,
    pub body_sha256: Option<String>,
    pub attempt_id: Option<String>,
}

impl From<&Receipt> for Provenance {
    fn from(receipt: &Receipt) -> Self {
        let e = &receipt.envelope;
        Self {
            target: Some(e.target.clone()),
            plumb_version: e.plumb_version.clone(),
            std_lock_sha256: e.std_lock_sha256.clone(),
            inputs_sha256: e.inputs_sha256.clone(),
            ir_sha256: e.ir_sha256.clone(),
            body_sha256: Some(e.body_sha256.clone()),
            attempt_id: Some(e.attempt_id.clone()),
        }
    }
}

/// The same selection for goals, axioms, requirements and a live explanation.
pub struct Selection<'a> {
    pub case: Option<&'a str>,
    pub theory: Option<&'a str>,
    pub scope: Option<&'a str>,
}

impl Selection<'_> {
    pub fn run_in(
        self,
        target: &Path,
        options: RunOptions,
        cache: &mut CheckCache,
        mut requirements: Option<&mut Requirements>,
    ) -> Result<CheckRun, RunnerError> {
        let inspect = requirements.as_deref_mut();
        let run = if let Some(case) = self.case {
            if self.theory.is_some() || self.scope.is_some() {
                return Err(RunnerError::Validation(
                    "a named audit supplies its own theory and scope".into(),
                ));
            }
            experiment_in(
                target,
                super::NamedAudit::Scope(case),
                options,
                cache,
                inspect,
            )?
        } else if self.theory.is_some() || self.scope.is_some() {
            let selection = AuditSelection {
                theory: self.theory,
                scope: self.scope,
                witness: None,
            };
            let before = cache.stats;
            let mut run = audit_in(target, selection, None, options, cache, inspect)?;
            run.modules = cache.stats.since(before);
            run
        } else {
            check_in(target, options, cache, inspect)?
        };
        if let Some(requirements) = requirements {
            requirements.provenance = Provenance::from(&run.receipt);
        }
        Ok(run)
    }
}
