use super::inspection::{Coverage, CoverageRequest, coverage};
use super::lineage::{Inventory, inventory};
use super::{RunOptions, RunnerError, modules::CheckCache};
use crate::evidence::{sha256_hex, write_receipt_atomic};
use plumb_check::lineage::SampleReview;
use plumb_evaluate::compare::forecast::{
    power::Power,
    score::{Score, score},
};
use serde::Serialize;
use std::fs;
use std::io::Write;
use std::path::Path;

#[derive(Serialize)]
pub struct Prospective {
    pub build_id: &'static str,
    pub commitment_sha256: Option<String>,
    pub verified: bool,
    pub score: Option<Score>,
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
        CoverageRequest::Forecast {
            role: &plan.role,
            minus: plan.minus.as_deref(),
        },
        options,
        cache,
    )?;
    let sample = design.study.sample_review(
        plan,
        coverage
            .theories
            .values()
            .flat_map(|trial| trial.body.findings.values()),
        coverage
            .forecast
            .iter()
            .flat_map(|f| f.predictions.values())
            .flat_map(|p| &p.inputs),
    );
    let power = coverage
        .forecast
        .as_ref()
        .filter(|f| f.unavailable.is_empty() && f.evidence_mismatches.is_empty())
        .map(|f| plan.assess(&f.predictions))
        .transpose()
        .map_err(RunnerError::Validation)?;
    let commitment_sha256 = if power.is_some() {
        // Bind verifier, inputs and numerical decisions. Paths, cache hits and wall times may vary.
        let evidence = coverage
            .theories
            .iter()
            .map(|(theory, trial)| {
                let p = &trial.requirements.provenance;
                (theory, &p.inputs_sha256, &p.ir_sha256, &p.body_sha256)
            })
            .collect::<Vec<_>>();
        Some(sha256_hex(&serde_json::to_vec(&(
            "plumb.forecast",
            super::BUILD_ID,
            &design.study_sha256,
            &coverage.snapshot_sha256,
            &coverage.std_lock_sha256,
            &coverage.sources,
            &coverage.artifacts,
            evidence,
            &coverage.forecast,
            &sample,
            &power,
        ))?))
    } else {
        None
    };
    Ok(Prospective {
        build_id: super::BUILD_ID,
        commitment_sha256,
        verified: false,
        score: None,
        design,
        sample,
        power,
        coverage,
    })
}

impl Prospective {
    pub fn verify(&mut self, expected: &str, outcomes: Option<&Path>) -> Result<(), RunnerError> {
        if self.commitment_sha256.as_deref() != Some(expected) {
            return Err(RunnerError::Validation("forecast commitment mismatch. Restore the committed build, inputs, study and audit settings before scoring".into()));
        }
        let Some(path) = outcomes else {
            self.verified = true;
            return Ok(());
        };
        let plan = self
            .design
            .study
            .forecast
            .as_ref()
            .expect("resolved design");
        let power = self.power.as_ref().expect("committed predictions");
        let bytes = fs::read(path).map_err(|source| RunnerError::IoPath {
            path: path.display().to_string(),
            source,
        })?;
        let digest = sha256_hex(&bytes);
        if self.coverage.artifacts.contains(&digest) {
            return Err(RunnerError::Validation(
                "outcome bytes already occur in the development inputs".into(),
            ));
        }
        self.score = Some(score(plan, power, &bytes, digest).map_err(RunnerError::Validation)?);
        self.verified = true;
        Ok(())
    }

    pub fn save(&self, dir: &Path) -> Result<(), RunnerError> {
        if self.score.is_some() {
            return Err(RunnerError::Validation(
                "an outcome score cannot be saved as a prospective forecast".into(),
            ));
        }
        let commitment = self.commitment_sha256.as_ref().ok_or_else(|| {
            RunnerError::Validation(
                "a commitment requires two predictions against the same evidence. Check forecast.unavailable and forecast.evidence_mismatches"
                    .into(),
            )
        })?;
        let plan = self
            .design
            .study
            .forecast
            .as_ref()
            .expect("resolved forecast");
        if let Some(parent) = dir.parent().filter(|p| !p.as_os_str().is_empty()) {
            fs::create_dir_all(parent)?;
        }
        fs::create_dir(dir).map_err(|source| RunnerError::IoPath {
            path: dir.display().to_string(),
            source,
        })?;
        let write = |path: &Path, bytes: &[u8]| -> Result<(), RunnerError> {
            let mut file = fs::File::create_new(path)?;
            file.write_all(bytes)?;
            file.sync_all()?;
            Ok(())
        };
        let sources = dir.join("sources");
        fs::create_dir(&sources)?;
        write(
            &sources.join("study.plumb.txt"),
            self.design.source_text.as_bytes(),
        )?;
        for (name, text) in &self.coverage.source_text {
            let filename = if name == "<entry>" {
                "candidate.plumb.txt".to_owned()
            } else {
                format!("library.{name}.plumb.txt")
            };
            write(&sources.join(filename), text.as_bytes())?;
        }
        for (label, theory) in [("null", &plan.null), ("alternative", &plan.alternative)] {
            let receipt = self.coverage.theories[theory].receipt();
            write_receipt_atomic(
                &dir.join(label),
                &receipt,
                &plumb_report::render_markdown(&receipt),
            )?;
        }
        let mut report = serde_json::to_vec_pretty(self)?;
        report.push(b'\n');
        write(&dir.join("forecast.json"), &report)?;
        write(
            &dir.join("commitment.sha256"),
            format!("{commitment}\n").as_bytes(),
        )
    }
}
