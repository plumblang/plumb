use super::{RunnerError, Severity, SourceFile, fs, render_diag, structure_diagnostics};
use crate::evidence::sha256_hex;
use crate::loader::locked_file;
use plumb_domain::verdict::ExperimentRecord;
use plumb_syntax::ast::{ExperimentClause, ItemKind, Module};
use plumb_syntax::parser::{Parse, UnitSymbols, expr_text, parse};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

#[derive(Debug, Serialize)]
pub struct ExperimentPlan {
    pub name: String,
    pub theory: String,
    pub scope: String,
    pub fixed: BTreeMap<String, String>,
    pub free: BTreeSet<String>,
    pub witness: Option<String>,
    pub witness_sha256: Option<String>,
    pub published_fit: Option<String>,
}

impl ExperimentPlan {
    pub(super) fn record(
        &self,
        prepared: &plumb_check::Prepared,
        repeated_fixed: &BTreeMap<String, String>,
    ) -> Result<ExperimentRecord, RunnerError> {
        let theory = prepared
            .program
            .resolved
            .theories
            .get(&self.theory)
            .ok_or_else(|| {
                RunnerError::Validation(format!("unknown audit theory `{}`", self.theory))
            })?;
        if !repeated_fixed.is_empty() {
            let symbols = UnitSymbols::from_units(&prepared.program.resolved.units);
            for (key, value) in repeated_fixed {
                let fixed = &self.fixed[key];
                let (expr, diagnostics) =
                    symbols.parse_complete_expr(&SourceFile::new(format!("witness.{key}"), value));
                let agrees = diagnostics.is_empty()
                    && (expr_text(&expr, 0) == *fixed || {
                        let (restriction, errors) = symbols
                            .parse_complete_expr(&SourceFile::new(format!("fix.{key}"), fixed));
                        errors.is_empty()
                            && plumb_evaluate::consistency::same_parameter_value(
                                &prepared.program,
                                theory,
                                key,
                                &restriction,
                                expr,
                            )
                    });
                if !agrees {
                    return Err(RunnerError::Validation(format!(
                        "audit `{}` witness disagrees with fixed parameter `{key}`",
                        self.name
                    )));
                }
            }
        }
        let free_parameters =
            plumb_evaluate::consistency::free_parameters(&prepared.program, theory)
                .into_iter()
                .filter(|name| !self.fixed.contains_key(*name))
                .map(str::to_owned)
                .collect::<BTreeSet<_>>();
        if !self.free.is_empty() && self.free != free_parameters {
            let mismatch = self
                .free
                .symmetric_difference(&free_parameters)
                .cloned()
                .collect::<Vec<_>>()
                .join(", ");
            return Err(RunnerError::Validation(format!(
                "audit `{}` must declare each varying parameter free exactly once. Exclude fixed and singleton parameters. Check {mismatch}",
                self.name
            )));
        }
        Ok(ExperimentRecord {
            name: self.name.clone(),
            theory: self.theory.clone(),
            free_parameters,
            witness_sha256: self.witness_sha256.clone(),
            published_fit: self.published_fit.clone(),
        })
    }

    pub(super) fn witness_bytes(&self, target: &Path) -> Result<Option<Vec<u8>>, RunnerError> {
        let Some(path) = self.witness.as_ref() else {
            return Ok(None);
        };
        let target = target.canonicalize()?;
        let root = target
            .parent()
            .ok_or_else(|| RunnerError::Validation("audit has no directory".into()))?;
        let bytes = fs::read(locked_file(root, path)?)?;
        if self.witness_sha256.as_deref() != Some(&sha256_hex(&bytes)) {
            return Err(RunnerError::Validation(format!(
                "audit `{}` witness `{path}` differs from its declared SHA-256",
                self.name
            )));
        }
        Ok(Some(bytes))
    }
}

pub(super) struct Witness {
    pub seed: Option<BTreeMap<String, String>>,
    pub repeated_fixed: BTreeMap<String, String>,
}

pub(super) fn witness(
    bytes: Option<&[u8]>,
    experiment: Option<&ExperimentPlan>,
) -> Result<Witness, RunnerError> {
    let mut witness = bytes
        .map(|bytes| super::parse_json_strict::<BTreeMap<String, String>>(bytes, "witness"))
        .transpose()?;
    let mut repeated_fixed = BTreeMap::new();
    if let (Some(plan), Some(seed)) = (experiment, &mut witness) {
        for key in plan.fixed.keys() {
            if let Some(value) = seed.remove(key) {
                repeated_fixed.insert(key.clone(), value);
            }
        }
        if seed.is_empty() {
            witness = None;
        }
    }
    Ok(Witness {
        seed: witness,
        repeated_fixed,
    })
}

pub(super) fn plans(module: &Module) -> Result<Vec<ExperimentPlan>, RunnerError> {
    let mut names = BTreeSet::new();
    let mut plans = Vec::new();
    let mut anonymous = false;
    for item in &module.items {
        let ItemKind::Audit {
            theory,
            scope,
            experiment,
        } = &item.kind
        else {
            continue;
        };
        let Some(experiment) = experiment else {
            anonymous = true;
            continue;
        };
        let name = &experiment.name.text;
        if !names.insert(name) {
            return Err(RunnerError::Validation(format!("duplicate audit `{name}`")));
        }
        let mut plan = ExperimentPlan {
            name: name.clone(),
            theory: theory.dotted(),
            scope: scope.dotted(),
            fixed: BTreeMap::new(),
            free: BTreeSet::new(),
            witness: None,
            witness_sha256: None,
            published_fit: None,
        };
        for c in &experiment.clauses {
            match &c.node {
                ExperimentClause::Free(id) => {
                    plan.free.insert(id.text.clone());
                }
                ExperimentClause::Fix(id, expr) => {
                    plan.fixed.insert(id.text.clone(), expr_text(expr, 0));
                }
                ExperimentClause::Witness { path, sha256 } => {
                    crate::loader::validate_relative(&path.value)?;
                    plan.witness = Some(path.value.clone());
                    plan.witness_sha256 = Some(sha256.value.clone());
                }
                ExperimentClause::Published(id) => {
                    plan.published_fit = Some(id.text.clone());
                }
            }
        }
        plans.push(plan);
    }
    if anonymous && !plans.is_empty() {
        return Err(RunnerError::Validation(
            "name every audit in a file with multiple experiments".into(),
        ));
    }
    Ok(plans)
}

pub(super) fn select(
    entry: &Parse,
    case: Option<&str>,
    explicit: bool,
) -> Result<Option<ExperimentPlan>, RunnerError> {
    let mut all = plans(&entry.module)?;
    if case.is_none() && (explicit || all.is_empty()) {
        return Ok(None);
    }
    if case.is_none() && all.len() == 1 {
        return Ok(all.pop());
    }
    if let Some(name) = case
        && let Some(index) = all.iter().position(|p| p.name == name)
    {
        return Ok(Some(all.remove(index)));
    }
    let choices = all
        .into_iter()
        .map(|plan| plan.name)
        .collect::<Vec<_>>()
        .join(", ");
    let problem = case.map_or_else(
        || "choose an experiment".into(),
        |name| format!("unknown experiment `{name}`"),
    );
    Err(RunnerError::Validation(format!(
        "{problem}. Use `--case <name>`. Available experiments: {choices}"
    )))
}

/// Parse declarations without running a candidate or loading its data.
pub fn experiments(target: &Path) -> Result<Vec<ExperimentPlan>, RunnerError> {
    let source = SourceFile::new(
        target.display().to_string(),
        fs::read_to_string(target).map_err(|source| RunnerError::IoPath {
            path: target.display().to_string(),
            source,
        })?,
    );
    let parsed = parse(&source);
    check_parse(target, &source, &parsed)?;
    plans(&parsed.module)
}

pub(super) fn check_parse(
    target: &Path,
    source: &SourceFile,
    entry: &Parse,
) -> Result<(), RunnerError> {
    if entry
        .diagnostics
        .iter()
        .any(|d| d.severity == Severity::Error)
    {
        let sources = std::slice::from_ref(source);
        return Err(RunnerError::Diagnostics {
            path: target.display().to_string(),
            rendered: entry
                .diagnostics
                .iter()
                .map(|d| render_diag(d, sources))
                .collect(),
            diagnostics: structure_diagnostics(&entry.diagnostics, sources),
        });
    }
    Ok(())
}
