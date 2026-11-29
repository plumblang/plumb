use crate::domain::{
    AssumptionLedger, CoverageMatrix, Disposition, ExecutionState, Finding, PremiseAdmissibility,
    UnassessedReason,
};
use crate::syntax::ast::ItemKind;
use crate::syntax::diag::{Code, Diagnostic, Label, Severity};
use crate::syntax::parser::{dump, parse};
use crate::syntax::span::SourceFile;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::collections::btree_map::Entry;

pub trait ArtifactStore {
    fn bytes(&self, sha256: &str) -> Option<&[u8]>;
}

#[derive(Debug, Clone, Default)]
pub struct MemoryStore {
    blobs: BTreeMap<String, Vec<u8>>,
}

impl MemoryStore {
    pub fn insert(&mut self, sha256: impl Into<String>, bytes: Vec<u8>) {
        self.blobs.insert(sha256.into(), bytes);
    }
}

impl ArtifactStore for MemoryStore {
    fn bytes(&self, sha256: &str) -> Option<&[u8]> {
        self.blobs.get(sha256).map(Vec::as_slice)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Report {
    pub diagnostics: Vec<Diagnostic>,
    pub findings: BTreeMap<String, Finding>,
    pub expectations: BTreeMap<String, bool>,
    pub coverage: CoverageMatrix,
    pub ir_sha256: String,
}

pub fn check(sources: &[SourceFile], _store: &dyn ArtifactStore) -> Report {
    let mut diagnostics = Vec::new();
    let mut obligations = BTreeMap::new();
    let mut has_error_item = false;
    let mut parsed_sources: Vec<_> = sources.iter().map(parse).collect();
    for parsed in &mut parsed_sources {
        diagnostics.append(&mut parsed.diagnostics);
        for item in &parsed.module.items {
            let (name, method) = match &item.kind {
                ItemKind::Claim { name, method, .. } | ItemKind::Compare { name, method, .. } => {
                    (name, method)
                }
                ItemKind::Error => {
                    // Module parsing recovers failed expressions at the item boundary.
                    has_error_item = true;
                    continue;
                }
                _ => continue,
            };
            match obligations.entry(name.text.as_str()) {
                Entry::Vacant(entry) => {
                    entry.insert((name.span, &method.name.text));
                }
                Entry::Occupied(entry) => {
                    let (first_span, _) = *entry.get();
                    let mut diagnostic = Diagnostic::syntax_error(
                        Code::DuplicateDefinition,
                        name.span,
                        format!("duplicate obligation `{}`", name.text),
                        "give each claim or comparison a distinct name",
                    );
                    diagnostic.secondary.push(Label {
                        span: first_span,
                        text: "first declared here".into(),
                    });
                    diagnostics.push(diagnostic);
                }
            }
        }
    }

    let mut findings = BTreeMap::new();
    let mut coverage = CoverageMatrix::default();
    let mut ir_sha256 = String::new();
    if !has_error_item
        && !diagnostics
            .iter()
            .any(|diag| diag.severity == Severity::Error)
    {
        for (name, (_, method)) in obligations {
            findings.insert(
                name.to_owned(),
                Finding {
                    obligation_id: name.to_owned(),
                    execution: ExecutionState::NotRun,
                    premise_admissibility: PremiseAdmissibility::Unchecked,
                    disposition: Disposition::Unassessed {
                        reason: UnassessedReason::NoApplicableChecker,
                    },
                    assumptions: AssumptionLedger::default(),
                    active_biases: Vec::new(),
                    checker_id: Some(method.clone()),
                    bridge_id: None,
                    measures: BTreeMap::new(),
                },
            );
        }
        coverage = CoverageMatrix::from_findings(&findings.values().cloned().collect::<Vec<_>>());

        let mut hasher = Sha256::new();
        for parsed in &parsed_sources {
            hasher.update(dump(&parsed.module));
        }
        ir_sha256 = format!("{:x}", hasher.finalize());
    }
    Report {
        diagnostics,
        findings,
        expectations: BTreeMap::new(),
        coverage,
        ir_sha256,
    }
}
