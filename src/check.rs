use crate::domain::{
    AssumptionLedger, CoverageMatrix, Disposition, ExecutionState, Finding, PremiseAdmissibility,
    UnassessedReason,
};
use crate::syntax::ast::ItemKind;
use crate::syntax::diag::{Diagnostic, Severity};
use crate::syntax::parser::{dump, parse};
use crate::syntax::span::SourceFile;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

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
    let mut obligations = Vec::new();
    let mut hasher = Sha256::new();
    for src in sources {
        let parsed = parse(src);
        diagnostics.extend(parsed.diagnostics);
        hasher.update(dump(&parsed.module));
        obligations.extend(
            parsed
                .module
                .items
                .into_iter()
                .filter_map(|item| match item.kind {
                    ItemKind::Claim { name, method, .. }
                    | ItemKind::Compare { name, method, .. } => Some((name.text, method.name.text)),
                    _ => None,
                }),
        );
    }

    let mut findings = BTreeMap::new();
    let mut coverage = CoverageMatrix::default();
    if !diagnostics
        .iter()
        .any(|diag| diag.severity == Severity::Error)
    {
        for (name, method) in obligations {
            findings.insert(
                name.clone(),
                Finding {
                    obligation_id: name,
                    execution: ExecutionState::NotRun,
                    premise_admissibility: PremiseAdmissibility::Unchecked,
                    disposition: Disposition::Unassessed {
                        reason: UnassessedReason::NoApplicableChecker,
                    },
                    assumptions: AssumptionLedger::default(),
                    active_biases: Vec::new(),
                    checker_id: Some(method),
                    bridge_id: None,
                    measures: BTreeMap::new(),
                },
            );
        }
        coverage = CoverageMatrix::from_findings(&findings.values().cloned().collect::<Vec<_>>());
    }
    Report {
        diagnostics,
        findings,
        expectations: BTreeMap::new(),
        coverage,
        ir_sha256: format!("{:x}", hasher.finalize()),
    }
}
