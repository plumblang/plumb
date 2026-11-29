use crate::domain::{
    AssumptionLedger, CoverageMatrix, Disposition, ExecutionState, Finding, PremiseAdmissibility,
    UnassessedReason,
};
use crate::syntax::ast::ItemKind;
use crate::syntax::diag::{Diagnostic, Severity};
use crate::syntax::elab::elaborate;
use crate::syntax::ir::expectation_matches;
use crate::syntax::parser::parse;
use crate::syntax::resolve::resolve_modules;
use crate::syntax::span::SourceFile;
use serde::{Deserialize, Serialize};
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

pub fn check(sources: &[SourceFile], store: &dyn ArtifactStore) -> Report {
    let mut diagnostics = Vec::new();
    let mut has_error_item = false;
    let mut modules = Vec::with_capacity(sources.len());

    for source in sources {
        let mut parsed = parse(source);
        diagnostics.append(&mut parsed.diagnostics);
        if parsed
            .module
            .items
            .iter()
            .any(|item| matches!(item.kind, ItemKind::Error))
        {
            has_error_item = true;
        }
        modules.push(parsed.module);
    }

    if has_error_item || has_errors(&diagnostics) {
        return empty_report(diagnostics);
    }

    let (resolved, mut resolve_diags) = resolve_modules(&modules);
    diagnostics.append(&mut resolve_diags);
    if has_errors(&diagnostics) {
        return empty_report(diagnostics);
    }

    let (elaborated, mut elab_diags) = elaborate(resolved, sources, store);
    diagnostics.append(&mut elab_diags);
    if has_errors(&diagnostics) {
        return empty_report(diagnostics);
    }

    let mut findings = BTreeMap::new();
    for (name, claim) in &elaborated.resolved.claims {
        findings.insert(
            name.clone(),
            Finding {
                obligation_id: name.clone(),
                execution: ExecutionState::NotRun,
                premise_admissibility: PremiseAdmissibility::Unchecked,
                disposition: Disposition::Unassessed {
                    reason: UnassessedReason::NoApplicableChecker,
                },
                assumptions: AssumptionLedger::default(),
                active_biases: Vec::new(),
                checker_id: Some(claim.method.name.text.clone()),
                bridge_id: None,
                measures: BTreeMap::new(),
            },
        );
    }
    for (name, compare) in &elaborated.resolved.compares {
        findings.insert(
            name.clone(),
            Finding {
                obligation_id: name.clone(),
                execution: ExecutionState::NotRun,
                premise_admissibility: PremiseAdmissibility::Unchecked,
                disposition: Disposition::Unassessed {
                    reason: UnassessedReason::NoApplicableChecker,
                },
                assumptions: AssumptionLedger::default(),
                active_biases: Vec::new(),
                checker_id: Some(compare.method.name.text.clone()),
                bridge_id: None,
                measures: BTreeMap::new(),
            },
        );
    }
    for name in elaborated.resolved.open_obligations.keys() {
        findings.insert(
            name.clone(),
            Finding {
                obligation_id: name.clone(),
                execution: ExecutionState::NotRun,
                premise_admissibility: PremiseAdmissibility::Unchecked,
                disposition: Disposition::Unassessed {
                    reason: UnassessedReason::NoCatalogueEntry,
                },
                assumptions: AssumptionLedger::default(),
                active_biases: Vec::new(),
                checker_id: None,
                bridge_id: None,
                measures: BTreeMap::new(),
            },
        );
    }

    let expectations = elaborated
        .expectations
        .iter()
        .filter_map(|(name, spec)| {
            findings
                .get(name)
                .map(|finding| (name.clone(), expectation_matches(finding, spec)))
        })
        .collect();

    let ordered_findings: Vec<Finding> = findings.values().cloned().collect();
    let coverage = CoverageMatrix::from_findings(&ordered_findings);

    Report {
        diagnostics,
        findings,
        expectations,
        coverage,
        ir_sha256: elaborated.ir_sha256,
    }
}

fn has_errors(diagnostics: &[Diagnostic]) -> bool {
    diagnostics
        .iter()
        .any(|diag| diag.severity == Severity::Error)
}

fn empty_report(diagnostics: Vec<Diagnostic>) -> Report {
    Report {
        diagnostics,
        findings: BTreeMap::new(),
        expectations: BTreeMap::new(),
        coverage: CoverageMatrix::default(),
        ir_sha256: String::new(),
    }
}
