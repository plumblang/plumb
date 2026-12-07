//! Per-module checked results that a module-artifact cache can persist and seed back.
//!
//! Resolution and elaboration stay whole-program. What a module contributes independently of
//! its importer is the verdict of each claim and fit it declares, with the ledger and factors
//! those carry. Only claims and fits whose dependency closure consists of further claims and
//! fits qualify: comparisons depend on the importer's audit context and Lean verdicts on the
//! installed toolchain, so both are always re-evaluated.

use crate::audit::Routed;
use crate::{
    ParseCache, ParsedProgram, Prepared, evaluate_obligations, has_errors, obligation_plan,
};
use plumb_domain::{ArtifactStore, Disposition, Factor, Finding};
use plumb_evaluate::compare::{ComparisonMemo, Factors};
use plumb_evaluate::lean::LeanEvidence;
use plumb_evaluate::linalg::CertificateSession;
use plumb_syntax::ast::Module;
use plumb_syntax::ir::ElaboratedProgram;
use plumb_syntax::span::{FileId, SourceFile};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

pub const MODULE_ARTIFACT_SCHEMA: &str = "plumb.module_artifact/v1";
const MODULE_INTERFACE_TAG: &str = "plumb.module_interface/v1";

/// Upstream findings and factors to reuse instead of re-evaluating, keyed by obligation id.
#[derive(Debug, Clone, Default)]
pub struct Seeds {
    pub findings: BTreeMap<String, Finding>,
    pub factors: Factors,
}

impl Seeds {
    pub fn is_empty(&self) -> bool {
        self.findings.is_empty()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CheckedObligation {
    /// SHA-256 of the obligation's canonical elaborated form; seeding requires the importer's
    /// elaboration of the same obligation to match it.
    pub item_sha256: String,
    pub finding: Finding,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ModuleResults {
    pub obligations: BTreeMap<String, CheckedObligation>,
    pub factors: BTreeMap<String, Factor>,
}

impl ModuleResults {
    /// Adds the requested obligations whose canonical form matches, with the factors they emit.
    pub fn seed(&self, wanted: &BTreeMap<String, String>, seeds: &mut Seeds) -> usize {
        let mut seeded = 0;
        for (id, item_sha256) in wanted {
            let Some(checked) = self.obligations.get(id) else {
                continue;
            };
            if checked.item_sha256 != *item_sha256 || checked.finding.obligation_id != *id {
                continue;
            }
            for (factor_id, factor) in self.factors.iter().filter(|(_, f)| f.fit == *id) {
                seeds
                    .factors
                    .insert(factor_id.clone(), Arc::new(factor.clone()));
            }
            seeds.findings.insert(id.clone(), checked.finding.clone());
            seeded += 1;
        }
        seeded
    }
}

fn sha256_hex(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

/// The module with every source position and comment removed. Formatting and comment edits
/// leave it unchanged; any change to a declaration, expression, proof or import does not.
pub fn canonical_module(module: &Module) -> String {
    fn strip(value: &mut serde_json::Value) {
        match value {
            serde_json::Value::Object(map) => {
                let is_span = map.len() == 3
                    && map.get("file").is_some_and(serde_json::Value::is_u64)
                    && map.get("start").is_some_and(serde_json::Value::is_u64)
                    && map.get("end").is_some_and(serde_json::Value::is_u64);
                if is_span {
                    *value = serde_json::Value::Null;
                    return;
                }
                map.remove("comments");
                map.values_mut().for_each(strip);
            }
            serde_json::Value::Array(items) => items.iter_mut().for_each(strip),
            _ => {}
        }
    }
    let mut value = serde_json::to_value(module).expect("AST serializes to JSON");
    strip(&mut value);
    value.to_string()
}

/// Hash of everything a dependent can observe through an import: the canonical module, the
/// data it pins and, transitively, the interfaces it imports.
pub fn interface_sha256(
    name: &str,
    canonical: &str,
    data: &BTreeMap<String, Option<String>>,
    imports: &BTreeMap<String, String>,
) -> String {
    let bytes = serde_json::to_vec(&(MODULE_INTERFACE_TAG, name, canonical, data, imports))
        .expect("interface fields serialize");
    sha256_hex(&bytes)
}

pub struct ArtifactKeyInput<'a> {
    pub build_id: &'a str,
    pub std_lock_sha256: &'a str,
    pub module: &'a str,
    pub source_sha256: &'a str,
    pub data: &'a BTreeMap<String, Option<String>>,
    pub imports: &'a BTreeMap<String, String>,
}

pub fn artifact_key(input: &ArtifactKeyInput<'_>) -> String {
    let bytes = serde_json::to_vec(&(
        MODULE_ARTIFACT_SCHEMA,
        input.build_id,
        input.std_lock_sha256,
        input.module,
        input.source_sha256,
        input.data,
        input.imports,
    ))
    .expect("artifact key fields serialize");
    sha256_hex(&bytes)
}

fn item_sha256(program: &ElaboratedProgram, id: &str) -> Option<String> {
    let p = &program.resolved;
    let key = if let Some(claim) = p.claims.get(id) {
        format!("claim:{}", claim.name)
    } else if p.fits.contains_key(id) {
        format!("fit:{id}")
    } else {
        return None;
    };
    program
        .canonical_items
        .get(&key)
        .map(|text| sha256_hex(text.as_bytes()))
}

fn seedable_kind(program: &ElaboratedProgram, id: &str) -> Option<FileId> {
    let p = &program.resolved;
    match (p.claims.get(id), p.fits.get(id)) {
        (Some(claim), _) if claim.method.name.text != "lean" => Some(claim.span.file),
        (None, Some(fit)) => Some(fit.span.file),
        _ => None,
    }
}

/// Upstream claims and fits in the plan, grouped by declaring file, with their canonical hashes.
pub fn seed_requests(prepared: &Prepared) -> BTreeMap<FileId, BTreeMap<String, String>> {
    let program = &prepared.program;
    let mut requests: BTreeMap<FileId, BTreeMap<String, String>> = BTreeMap::new();
    for id in prepared.obligation_order() {
        let Some(file) = seedable_kind(program, id) else {
            continue;
        };
        if prepared.entry_files.contains(&file) {
            continue;
        }
        if let Some(sha) = item_sha256(program, id) {
            requests.entry(file).or_default().insert(id.clone(), sha);
        }
    }
    requests
}

/// Checks library module `name` as every importer sees it, under an entry that only imports
/// it, and returns the verdicts of the claims and fits it declares that do not depend on a
/// comparison, a Lean proof or an unevaluated obligation. Returns `None` when the module does
/// not check cleanly on its own.
pub fn check_module(
    name: &str,
    library: &BTreeMap<String, SourceFile>,
    store: &dyn ArtifactStore,
    cache: &mut ParseCache,
    memo: &CertificateSession,
) -> Option<ModuleResults> {
    let file = library.get(name)?.id;
    let entry = SourceFile::new("<module artifact>", format!("import {name}\n"));
    let parsed = ParsedProgram::read(std::slice::from_ref(&entry), library, false, cache).ok()?;
    let mut prepared = parsed.prepare(store, None).ok()?;
    if has_errors(&prepared.diagnostics) {
        return None;
    }
    let program = &mut prepared.program;
    let own: BTreeSet<String> = program
        .resolved
        .claims
        .iter()
        .filter(|(_, c)| c.span.file == file)
        .map(|(id, _)| id.clone())
        .chain(
            program
                .resolved
                .fits
                .iter()
                .filter(|(_, f)| f.span.file == file)
                .map(|(id, _)| id.clone()),
        )
        .collect();
    program.resolved.entry_obligations = own.clone();
    let plan = obligation_plan(program);
    let mut factors = Factors::new();
    let findings = evaluate_obligations(
        program,
        &LeanEvidence::new(),
        &plan,
        &ComparisonMemo::new(memo),
        &mut factors,
        &mut Routed::new(),
        &Seeds::default(),
    );
    let (order, deps) = &plan;
    let mut sound = BTreeSet::new();
    for id in order {
        let evaluated = findings
            .get(id)
            .is_some_and(|f| matches!(f.disposition, Disposition::Evaluated { .. }));
        if evaluated
            && seedable_kind(program, id).is_some()
            && deps
                .get(id)
                .into_iter()
                .flatten()
                .all(|dep| sound.contains(dep))
        {
            sound.insert(id.clone());
        }
    }
    let mut results = ModuleResults::default();
    for id in own.iter().filter(|id| sound.contains(*id)) {
        let Some(item_sha256) = item_sha256(program, id) else {
            continue;
        };
        results.obligations.insert(
            id.clone(),
            CheckedObligation {
                item_sha256,
                finding: findings[id].clone(),
            },
        );
        for (factor_id, factor) in factors.iter().filter(|(_, f)| f.fit == *id) {
            results
                .factors
                .insert(factor_id.clone(), Factor::clone(factor));
        }
    }
    Some(results)
}
