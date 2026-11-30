use crate::domain::{
    AssumptionLedger, AuditBody, CoverageMatrix, Disposition, ExecutionState, Finding,
    PremiseAdmissibility, RefusalReason, ScopeId, UnassessedReason,
};
use crate::evaluate::claims::evaluate_claim;
use crate::evaluate::compare::evaluate_compare;
use crate::evaluate::lean::evaluate_lean_claim;
use crate::syntax::ast::{ItemKind, ScopeEntry};
use crate::syntax::diag::{Diagnostic, Severity};
use crate::syntax::elab::elaborate;
use crate::syntax::ir::{ElaboratedProgram, expectation_matches};
use crate::syntax::parser::parse;
use crate::syntax::resolve::resolve_modules;
use crate::syntax::span::SourceFile;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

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

impl Report {
    pub fn to_audit_body(&self, scope_id: Option<ScopeId>) -> AuditBody {
        AuditBody {
            schema_version: "plumb.audit_body/v1".to_string(),
            ir_sha256: self.ir_sha256.clone(),
            scope_id,
            coverage: self.coverage.clone(),
            findings: self.findings.clone(),
            expectations: self.expectations.clone(),
            emitted_artifacts: BTreeMap::new(),
        }
    }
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

    let findings = evaluate_obligations(&elaborated, store);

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

fn evaluate_obligations(
    elaborated: &ElaboratedProgram,
    store: &dyn ArtifactStore,
) -> BTreeMap<String, Finding> {
    let mut after_edges: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for scope in elaborated.resolved.scopes.values() {
        for entry in &scope.entries {
            if let ScopeEntry::Obligation { target, after } = &entry.node
                && !after.is_empty()
            {
                let deps = after_edges.entry(target.dotted()).or_default();
                for dep in after {
                    let dep_name = dep.dotted();
                    if !deps.contains(&dep_name) {
                        deps.push(dep_name);
                    }
                }
            }
        }
    }

    let mut all_names: BTreeSet<String> = BTreeSet::new();
    all_names.extend(elaborated.resolved.claims.keys().cloned());
    all_names.extend(elaborated.resolved.compares.keys().cloned());
    all_names.extend(elaborated.resolved.open_obligations.keys().cloned());

    let order = topo_order(&all_names, &after_edges);
    let mut findings: BTreeMap<String, Finding> = BTreeMap::new();

    for name in order {
        let mut upstream_ledger = AssumptionLedger::default();
        let mut blocker: Option<String> = None;
        if let Some(deps) = after_edges.get(&name) {
            for dep in deps {
                if let Some(prev) = findings.get(dep) {
                    upstream_ledger.extend_from(&prev.assumptions);
                    if blocker.is_none() && matches!(prev.disposition, Disposition::Blocked { .. })
                    {
                        blocker = Some(dep.clone());
                    }
                }
            }
        }

        if let Some(blocked_by) = blocker {
            let mut own_ledger = own_obligation_ledger(elaborated, &name);
            own_ledger.extend_from(&upstream_ledger);
            findings.insert(
                name.clone(),
                Finding {
                    obligation_id: name,
                    execution: ExecutionState::NotRun,
                    premise_admissibility: PremiseAdmissibility::Unchecked,
                    disposition: Disposition::Blocked {
                        reason: RefusalReason::BlockedByUpstream,
                        blocked_by: Some(blocked_by.clone()),
                        detail: format!("Upstream obligation `{blocked_by}` is blocked."),
                    },
                    assumptions: own_ledger,
                    active_biases: Vec::new(),
                    checker_id: None,
                    bridge_id: None,
                    measures: BTreeMap::new(),
                },
            );
            continue;
        }

        let mut finding = if let Some(claim) = elaborated.resolved.claims.get(&name) {
            if claim.method.name.text == "lean" {
                evaluate_lean_claim(elaborated, claim, store)
            } else {
                evaluate_claim(elaborated, claim)
            }
        } else if let Some(compare) = elaborated.resolved.compares.get(&name) {
            evaluate_compare(elaborated, compare)
        } else {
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
            }
        };
        finding.assumptions.extend_from(&upstream_ledger);
        findings.insert(name, finding);
    }

    findings
}

fn own_obligation_ledger(elaborated: &ElaboratedProgram, name: &str) -> AssumptionLedger {
    if let Some(claim) = elaborated.resolved.claims.get(name) {
        crate::evaluate::ledger::collect_claim_ledger(&elaborated.resolved, claim)
    } else if let Some(compare) = elaborated.resolved.compares.get(name) {
        crate::evaluate::ledger::collect_compare_ledger(&elaborated.resolved, compare)
    } else {
        AssumptionLedger::default()
    }
}

fn topo_order(nodes: &BTreeSet<String>, deps: &BTreeMap<String, Vec<String>>) -> Vec<String> {
    let mut indegree: BTreeMap<String, usize> = nodes.iter().map(|n| (n.clone(), 0)).collect();
    let mut dependents: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (node, node_deps) in deps {
        if !nodes.contains(node) {
            continue;
        }
        for dep in node_deps {
            if dep != node && nodes.contains(dep) {
                *indegree.entry(node.clone()).or_insert(0) += 1;
                dependents
                    .entry(dep.clone())
                    .or_default()
                    .push(node.clone());
            }
        }
    }

    let mut ready: BTreeSet<String> = indegree
        .iter()
        .filter(|(_, deg)| **deg == 0)
        .map(|(n, _)| n.clone())
        .collect();
    let mut order = Vec::with_capacity(nodes.len());
    while let Some(next) = ready.pop_first() {
        order.push(next.clone());
        if let Some(children) = dependents.get(&next) {
            for child in children {
                if let Some(deg) = indegree.get_mut(child) {
                    *deg = deg.saturating_sub(1);
                    if *deg == 0 {
                        ready.insert(child.clone());
                    }
                }
            }
        }
    }
    // Any remaining nodes (in a scope-after cycle, before M3 P0330 rejects cycles) follow lexicographic order.
    for node in nodes {
        if !order.contains(node) {
            order.push(node.clone());
        }
    }
    order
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
