//! Reverse index over independent runs against one loaded referee.
use super::super::{AuditRequest, audit_loaded, experiments, prepare_embedded_std};
use super::{AuditSelection, CheckCache, Provenance, Requirements, RunOptions, RunnerError};
use crate::loader::load_audit_program_in;
use plumb_domain::{AttemptEnvelope, AuditBody, Receipt};
use plumb_evaluate::compare::forecast::{self, Comparison, Prediction};
use plumb_evaluate::compare::forecast::{power::GaussianTarget, suggest::Suggestions};
use plumb_evaluate::compare::revision::{self, Revision};
use plumb_syntax::ast::ItemKind;
use plumb_syntax::ir::ElaboratedProgram;
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

#[derive(Serialize)]
pub struct Coverage {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub suggestions: Option<Suggestions>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub forecast: Option<Forecast>,
    pub scope: String,
    pub snapshot_sha256: String,
    pub std_lock_sha256: String,
    pub sources: BTreeMap<String, String>,
    #[serde(skip)]
    pub(crate) source_text: BTreeMap<String, String>,
    pub artifacts: BTreeSet<String>,
    pub observations: BTreeMap<String, BTreeMap<String, Vec<Block>>>,
    pub theories: BTreeMap<String, Trial>,
}

pub enum CoverageRequest<'a> {
    Index,
    Forecast {
        role: &'a str,
        minus: Option<&'a str>,
    },
    Suggest {
        size_power: Option<(&'a str, &'a str)>,
    },
}

#[derive(Serialize)]
pub struct Forecast {
    pub role: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub minus: Option<String>,
    pub predictions: BTreeMap<String, Prediction>,
    pub unavailable: BTreeMap<String, String>,
    pub evidence_mismatches: BTreeMap<String, &'static str>,
    pub comparison: Comparison,
}

#[derive(Serialize)]
pub struct Trial {
    pub requirements: Requirements,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub revision: Option<Revision>,
    #[serde(flatten)]
    pub body: AuditBody,
    #[serde(skip)]
    envelope: AttemptEnvelope,
    #[serde(skip)]
    schema_version: String,
    pub warnings: Vec<String>,
}

impl Trial {
    pub(crate) fn receipt(&self) -> Receipt {
        Receipt {
            schema_version: self.schema_version.clone(),
            envelope: self.envelope.clone(),
            body: self.body.clone(),
        }
    }
}

#[derive(Serialize)]
pub struct Block {
    pub id: String,
    pub name: String,
    pub declared: bool,
    pub observed: bool,
    pub joint_excluded: bool,
    pub primary_core_member: Option<bool>,
    pub block_result: &'static str,
    pub goals: Vec<String>,
}

pub fn coverage(
    target: &Path,
    scope: &str,
    theories: &[String],
    observation: Option<&str>,
    request: CoverageRequest<'_>,
    options: RunOptions<'_>,
    cache: &mut CheckCache,
) -> Result<Coverage, RunnerError> {
    if options.out_dir.is_some()
        || options.parent.is_some()
        || options.boltzmann.is_some()
        || options.fix.is_some()
    {
        return Err(RunnerError::Validation("coverage runs unmodified domains without an output directory, parent or external backend".into()));
    }
    let (role, suggestions) = match request {
        CoverageRequest::Index => (None, None),
        CoverageRequest::Forecast { role, minus } => (Some((role, minus)), None),
        CoverageRequest::Suggest { size_power } => {
            let gaussian = size_power
                .map(|(a, p)| GaussianTarget::parse(a, p))
                .transpose()
                .map_err(RunnerError::Validation)?;
            (
                None,
                Some(Suggestions {
                    gaussian,
                    ..Default::default()
                }),
            )
        }
    };
    prepare_embedded_std(target, options.cache)?;
    let mut loaded = load_audit_program_in(
        target,
        options.std_root,
        Some(scope),
        None,
        options.locked,
        options.offline,
        cache.artifacts(),
    )?;
    let entry = loaded.parses.get(&loaded.entry_file);
    experiments::check_parse(target, &loaded.entry_file, &entry)?;
    let selected: BTreeSet<_> = if theories.is_empty() {
        entry
            .module
            .items
            .iter()
            .filter_map(|i| match &i.kind {
                ItemKind::Theory { name, .. } => Some(name.text.clone()),
                _ => None,
            })
            .collect()
    } else {
        let names: BTreeSet<_> = theories.iter().cloned().collect();
        if names.len() != theories.len() {
            return Err(RunnerError::Validation(
                "select each theory only once".into(),
            ));
        }
        names
    };
    if selected.is_empty() {
        return Err(RunnerError::Validation(
            "no theory declared in the entry. Pass --theory to audit an imported theory".into(),
        ));
    }
    if role.is_some() && selected.len() != 2 {
        return Err(RunnerError::Validation(
            "forecast needs exactly two distinct theories. Repeat --theory to select them".into(),
        ));
    }
    if suggestions.is_some() && selected.len() < 2 {
        return Err(RunnerError::Validation(
            "suggesting a discriminating measurement needs at least two distinct theories. Use discover to find observations for one theory".into(),
        ));
    }
    let mut result = Coverage {
        suggestions,
        forecast: role.map(|(r, minus)| Forecast {
            role: r.into(),
            minus: minus.map(str::to_owned),
            predictions: BTreeMap::new(),
            unavailable: BTreeMap::new(),
            evidence_mismatches: BTreeMap::new(),
            comparison: Comparison::Unresolved {
                reason:
                    "both predictions require complete accepted audits and an evaluable scalar role"
                        .into(),
            },
        }),
        scope: scope.to_owned(),
        snapshot_sha256: loaded.inputs_sha256.clone(),
        std_lock_sha256: loaded.std_lock_sha256.clone(),
        source_text: loaded
            .modules
            .iter()
            .filter(|(name, _)| role.is_some() && !plumb_stdlib::is_std_module(name))
            .map(|(name, s)| (name.clone(), s.text.clone()))
            .chain(role.map(|_| ("<entry>".into(), loaded.entry_file.text.clone())))
            .collect(),
        sources: loaded
            .modules
            .iter()
            .filter(|(name, _)| !plumb_stdlib::is_std_module(name))
            .map(|(name, s)| (name.clone(), crate::evidence::sha256_hex(s.text.as_bytes())))
            .chain([(
                "<entry>".into(),
                crate::evidence::sha256_hex(loaded.entry_file.text.as_bytes()),
            )])
            .collect(),
        artifacts: BTreeSet::new(),
        observations: BTreeMap::new(),
        theories: BTreeMap::new(),
    };
    for theory in selected {
        let mut snapshot = loaded.clone();
        let selection = AuditSelection {
            theory: Some(&theory),
            scope: Some(scope),
            witness: None,
        };
        let request = AuditRequest::read(target, &mut snapshot, selection, None, options)?;
        let mut requirements = Requirements::default();
        let mut revision = None;
        let run = audit_loaded(
            target,
            snapshot,
            request,
            options,
            cache,
            Some(
                |program: &ElaboratedProgram, name: &str, report: &plumb_check::Report| {
                    requirements.record(program, Some(name), report);
                    if let Some(summary) = &report.audit_summary {
                        revision = revision::review(program, summary, &report.findings);
                    }
                    result.artifacts.extend(
                        program
                            .artifacts
                            .values()
                            .filter_map(|a| a.file_sha256().map(str::to_owned)),
                    );
                    if let Some(search) = &mut result.suggestions
                        && let Some(summary) = &report.audit_summary
                    {
                        search.record(program, name, summary, &report.findings);
                    }
                    if let Some(f) = &mut result.forecast
                        && let Some(summary) = &report.audit_summary
                    {
                        let prediction = match &f.minus {
                            Some(other) => forecast::predict_difference(
                                program,
                                name,
                                [&f.role, other],
                                summary,
                                &report.findings,
                            ),
                            None => {
                                forecast::predict(program, name, &f.role, summary, &report.findings)
                            }
                        };
                        match prediction {
                            Ok(prediction) => {
                                f.predictions.insert(name.into(), prediction);
                            }
                            Err(reason) => {
                                f.unavailable.insert(name.into(), reason);
                            }
                        }
                    }
                },
            ),
            None,
        )?;
        requirements.provenance = Provenance::from(&run.receipt);
        let body = run.receipt.body;
        result.artifacts.extend(
            body.artifact_provenance
                .values()
                .flat_map(|p| p.inputs.iter().map(|input| input.sha256.clone())),
        );
        body.audit_summary
            .as_ref()
            .ok_or_else(|| RunnerError::Validation(format!("no audit summary for `{theory}`")))?;
        for (id, block) in &requirements.obligations {
            let names = block
                .declared
                .iter()
                .chain(&block.observed)
                .collect::<BTreeSet<_>>();
            for name in names {
                let symbol = &requirements.observations[name].symbol;
                let observed = block.observed.contains(name);
                let primary_core_member = body
                    .findings
                    .get(id)
                    .and_then(|f| f.measures.get("conflict_core"))
                    .and_then(|m| m.as_str())
                    .map(|core| core.split(',').any(|member| member.trim() == name));
                let block_result = if !observed && block.supersession.is_some() {
                    "superseded"
                } else {
                    block
                        .disposition
                        .as_ref()
                        .map_or("unassessed", |d| d.class_key())
                };
                result
                    .observations
                    .entry(symbol.clone())
                    .or_default()
                    .entry(theory.clone())
                    .or_default()
                    .push(Block {
                        id: id.clone(),
                        name: name.clone(),
                        declared: block.declared.contains(name),
                        observed,
                        primary_core_member,
                        joint_excluded: body.coverage.joint_excluded.contains(id),
                        block_result,
                        goals: body
                            .open_goals
                            .iter()
                            .filter(|g| g.block.as_ref() == Some(id))
                            .map(|g| g.id.clone())
                            .collect(),
                    });
            }
        }
        result.theories.insert(
            theory,
            Trial {
                body,
                revision,
                envelope: run.receipt.envelope,
                schema_version: run.receipt.schema_version,
                requirements,
                warnings: run
                    .report
                    .diagnostics
                    .iter()
                    .map(|d| format!("{} {}", d.code.as_str(), d.message))
                    .collect(),
            },
        );
    }
    if let Some(search) = &mut result.suggestions {
        search.finish(
            result
                .theories
                .iter()
                .map(|(name, trial)| (name, &trial.body.findings))
                .collect(),
        );
    }
    if let Some(f) = &mut result.forecast {
        let mut predictions = f.predictions.values();
        if let (Some(a), Some(b)) = (predictions.next(), predictions.next()) {
            f.evidence_mismatches = forecast::evidence_mismatches(
                &result.theories[&a.theory].body.findings,
                &result.theories[&b.theory].body.findings,
            );
            f.comparison = if f.evidence_mismatches.is_empty() {
                forecast::compare(a, b)
            } else {
                Comparison::Unresolved { reason: "the audits do not establish a common empirical test. Check evidence_mismatches".into() }
            };
        }
    }
    if let Some(query) = observation {
        let qualified = query.replacen("::", ".", 1);
        result.observations.retain(|symbol, trials| {
            *symbol == qualified || trials.values().flatten().any(|b| b.name == query)
        });
        if result.observations.len() != 1 {
            return Err(RunnerError::Validation(format!(
                "expected one observation `{query}` in these audits, found {}. Use an observation symbol from coverage",
                result.observations.len()
            )));
        }
    }
    for rows in result.observations.values_mut() {
        for theory in result.theories.keys() {
            rows.entry(theory.clone()).or_default();
        }
    }
    Ok(result)
}
