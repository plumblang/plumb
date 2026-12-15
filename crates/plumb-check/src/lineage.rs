//! Study annotations are read only after an audit. They introduce no referee symbols.
mod cores;
mod inputs;
mod sample;
pub use sample::SampleReview;

use inputs::Inputs;
use plumb_domain::{AuditStatus, Receipt};
use plumb_stdlib::is_std_module;
use plumb_syntax::ast::{self, StrLit, StudyEntry};
use plumb_syntax::diag::{Code, Diagnostic};
use plumb_syntax::span::Span;
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};

type Families = BTreeSet<String>;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum FitRelation {
    NoPublishedPoint,
    SharesFitInputs,
    OutsideFit,
    Unknown,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ControlRelation {
    ControlTension,
    SharesControlData,
    OutsideControl,
    Unknown,
}

#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct ConflictLineage {
    pub observations: BTreeSet<String>,
    pub control_relation: ControlRelation,
    pub fit_relation: FitRelation,
    pub unrelated_to_fit_and_control: Option<bool>,
    pub shared_families: BTreeSet<String>,
}

#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct Analysis {
    pub study: String,
    pub audit_status: AuditStatus,
    pub receipt_attempt_id: String,
    pub control_attempt_id: Option<String>,
    pub fit_source: Option<String>,
    pub fit_id: Option<String>,
    pub conflict_lineage: Vec<ConflictLineage>,
}

#[derive(Serialize)]
pub struct Study {
    pub name: String,
    pub datasets: Families,
    pub fits: BTreeMap<String, PublishedFit>,
    pub identities: BTreeMap<String, Families>,
    pub reviewed: BTreeSet<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub forecast: Option<plumb_evaluate::compare::forecast::design::Design>,
}

#[derive(Serialize)]
pub struct PublishedFit {
    pub source: String,
    pub datasets: Families,
}

fn duplicate(kind: &str, name: &str, span: Span) -> Box<Diagnostic> {
    Box::new(Diagnostic::syntax_error(
        Code::DuplicateDefinition,
        span,
        format!("duplicate {kind} `{name}`"),
        format!("list this {kind} only once"),
    ))
}

fn unknown(kind: &str, name: &str, span: Span) -> Box<Diagnostic> {
    Box::new(Diagnostic::syntax_error(
        Code::UnresolvedName,
        span,
        format!("unknown {kind} `{name}`"),
        format!("declare the {kind} in this study or correct the reference"),
    ))
}

fn check_text(literal: &StrLit, kind: &str) -> Result<(), Box<Diagnostic>> {
    let text = &literal.value;
    if text.is_empty() || text.trim() != text || text.contains(char::is_control) {
        return Err(Box::new(Diagnostic::syntax_error(
            Code::InvalidArgument,
            literal.span,
            format!("invalid {kind}"),
            "use nonempty text without surrounding whitespace or control characters",
        )));
    }
    Ok(())
}

impl Study {
    pub fn resolve(study: &ast::Study) -> Result<Self, Box<Diagnostic>> {
        let mut declared = Families::new();
        let mut sources = BTreeMap::new();
        for entry in &study.entries {
            match &entry.node {
                StudyEntry::Datasets(names) => {
                    for name in names {
                        check_text(name, "dataset name")?;
                        if !declared.insert(name.value.clone()) {
                            return Err(duplicate("dataset", &name.value, name.span));
                        }
                    }
                }
                StudyEntry::Source { name, pin } => {
                    check_text(pin, "source pin")?;
                    if sources.insert(&name.text, &pin.value).is_some() {
                        return Err(duplicate("source", &name.text, name.span));
                    }
                }
                _ => {}
            }
        }
        let families = |names: &[StrLit]| {
            let mut ids = Families::new();
            for name in names {
                if !declared.contains(&name.value) {
                    return Err(unknown("dataset", &name.value, name.span));
                }
                if !ids.insert(name.value.clone()) {
                    return Err(duplicate("dataset", &name.value, name.span));
                }
            }
            Ok(ids)
        };
        let mut fits = BTreeMap::new();
        let mut identities = BTreeMap::new();
        let mut reviewed = BTreeSet::new();
        let mut forecast = None;
        for entry in &study.entries {
            match &entry.node {
                StudyEntry::Fit {
                    name,
                    source,
                    datasets,
                } => {
                    let Some(&pin) = sources.get(&source.text) else {
                        return Err(unknown("source", &source.text, source.span));
                    };
                    let fit = PublishedFit {
                        source: pin.clone(),
                        datasets: families(datasets)?,
                    };
                    if fits.insert(name.text.clone(), fit).is_some() {
                        return Err(duplicate("published fit", &name.text, name.span));
                    }
                }
                StudyEntry::Identity { key, datasets } => {
                    if identities
                        .insert(key.dotted(), families(datasets)?)
                        .is_some()
                    {
                        return Err(duplicate("identity", &key.dotted(), key.span));
                    }
                }
                StudyEntry::Forecast(plan) => {
                    if forecast.is_some() {
                        return Err(duplicate("forecast", &plan.role.dotted(), entry.span));
                    }
                    forecast = Some(
                        plumb_evaluate::compare::forecast::design::Design::resolve(plan, &declared)
                            .map_err(|(span, reason)| {
                                Box::new(Diagnostic::syntax_error(
                                    Code::InvalidArgument,
                                    span,
                                    reason,
                                    "check the forecast design in this study",
                                ))
                            })?,
                    );
                }
                StudyEntry::Reviewed(key) if !reviewed.insert(key.dotted()) => {
                    return Err(duplicate("reviewed observation", &key.dotted(), key.span));
                }
                _ => {}
            }
        }
        if fits.is_empty() && identities.is_empty() && forecast.is_none() {
            return Err(Box::new(Diagnostic::syntax_error(
                Code::InvalidArgument,
                study.name.span,
                "study has no fits or identities",
                "declare the datasets used in a fit or identify a receipt input",
            )));
        }
        Ok(Self {
            name: study.name.text.clone(),
            datasets: declared,
            fits,
            identities,
            reviewed,
            forecast,
        })
    }
}

struct Core<'a> {
    symbols: BTreeSet<String>,
    families: Families,
    qualified: bool,
    inputs: Inputs<'a>,
}

#[derive(Default)]
struct Control<'a> {
    cores: Vec<Core<'a>>,
    complete: bool,
}

#[derive(Clone, Copy)]
enum Symbols {
    Workspace,
    StandardOnly,
}

impl Symbols {
    fn shared(subject: &Receipt, reference: &Receipt) -> Self {
        let a = &subject.envelope;
        let b = &reference.envelope;
        let shared = match (&a.workspace_lock_sha256, &b.workspace_lock_sha256) {
            (Some(x), Some(y)) => x == y,
            (None, None) => a.inputs_sha256 == b.inputs_sha256,
            _ => false,
        };
        if shared {
            Self::Workspace
        } else {
            Self::StandardOnly
        }
    }

    fn includes(self, symbol: &str) -> bool {
        matches!(self, Self::Workspace) || is_std_module(symbol)
    }
}

impl Study {
    fn identify<'a>(&self, cores: cores::Cores<'a>, names: Symbols) -> Vec<Core<'a>> {
        cores
            .into_iter()
            .map(|(mut symbols, members)| {
                symbols.retain(|id| names.includes(id));
                let mut families = Families::new();
                let mut inputs = Inputs::default();
                let mut qualified = true;
                for member in members {
                    // Positive overlaps survive an unreviewed member. Disjointness does not.
                    qualified &= inputs.identify(self, names, member, &mut families);
                }
                Core {
                    symbols,
                    families,
                    qualified,
                    inputs,
                }
            })
            .collect()
    }

    pub fn analyze(
        &self,
        receipt: &Receipt,
        control: Option<&Receipt>,
        fit_id: Option<&str>,
    ) -> Result<Analysis, String> {
        let fit_id = match receipt
            .body
            .audit_summary
            .as_ref()
            .and_then(|summary| summary.experiment.as_ref())
        {
            Some(case) => {
                let declared = case.published_fit.as_deref();
                if fit_id.is_some() && fit_id != declared {
                    return Err(format!(
                        "the fit must match the published fit declared by audit `{}`",
                        case.name
                    ));
                }
                declared
            }
            None => fit_id,
        };
        let fit = fit_id
            .map(|id| {
                self.fits
                    .get(id)
                    .ok_or_else(|| format!("unknown published fit `{id}` in study `{}`", self.name))
            })
            .transpose()?;
        let mut lineage = BTreeMap::new();
        let subject = cores::conflicts(receipt, &mut lineage)?;
        let baseline = if let Some(reference) = control {
            if reference.envelope.std_lock_sha256 != receipt.envelope.std_lock_sha256 {
                return Err("receipt and control use different standard library locks".into());
            }
            let names = Symbols::shared(receipt, reference);
            lineage.retain(|id, _| names.includes(id));
            let conflicts = cores::conflicts(reference, &mut lineage)
                .map_err(|error| format!("control: {error}"))?;
            Control {
                cores: self.identify(conflicts.cores, names),
                complete: conflicts.complete,
            }
        } else {
            Control::default()
        };
        let conflict_lineage = self
            .identify(subject.cores, Symbols::Workspace)
            .into_iter()
            .map(|core| core.classify(fit, &baseline))
            .collect();
        Ok(Analysis {
            study: self.name.clone(),
            audit_status: subject.status,
            receipt_attempt_id: receipt.envelope.attempt_id.clone(),
            control_attempt_id: control.map(|r| r.envelope.attempt_id.clone()),
            fit_source: fit.map(|f| f.source.clone()),
            fit_id: fit_id.map(str::to_owned),
            conflict_lineage,
        })
    }
}

impl Core<'_> {
    fn classify(self, fit: Option<&PublishedFit>, control: &Control<'_>) -> ConflictLineage {
        let shared_families: Families = fit.map_or_else(Families::new, |fit| {
            self.families.intersection(&fit.datasets).cloned().collect()
        });
        let fit_relation = if fit.is_none() {
            FitRelation::NoPublishedPoint
        } else if !shared_families.is_empty() {
            FitRelation::SharesFitInputs
        } else if self.qualified {
            FitRelation::OutsideFit
        } else {
            FitRelation::Unknown
        };
        let controls = &control.cores;
        let control_relation = if controls.iter().any(|c| self.symbols.is_subset(&c.symbols)) {
            ControlRelation::ControlTension
        } else if controls
            .iter()
            .any(|c| self.inputs.overlaps(&c.inputs) || !self.families.is_disjoint(&c.families))
        {
            ControlRelation::SharesControlData
        } else if self.qualified && control.complete && controls.iter().all(|c| c.qualified) {
            ControlRelation::OutsideControl
        } else {
            ControlRelation::Unknown
        };
        let unrelated_to_fit_and_control = match (fit_relation, control_relation) {
            (FitRelation::NoPublishedPoint, _) => None,
            (FitRelation::SharesFitInputs, _)
            | (_, ControlRelation::ControlTension | ControlRelation::SharesControlData) => {
                Some(false)
            }
            (FitRelation::OutsideFit, ControlRelation::OutsideControl) => Some(true),
            _ => None,
        };
        ConflictLineage {
            observations: self.symbols,
            control_relation,
            fit_relation,
            unrelated_to_fit_and_control,
            shared_families,
        }
    }
}
