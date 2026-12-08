//! Per-module checked results and baseline replays that a module cache can persist and seed back.
//!
//! Resolution and elaboration stay whole-program. A checked module holds the kernel result
//! of each claim and fit it declares, with the factors those emit, as computed inside one
//! importing program. Kernels read program-wide declarations (correlations, bridges, scopes,
//! reductions, the audit selection), so a checked module is keyed to `context_sha256` of that
//! program. Whether the obligation runs and the upstream assumptions and discharges its ledger
//! records are never stored: `evaluate_obligations` derives them from the importer's own
//! dependencies on every run. Comparisons depend on the importer's audit context and Lean
//! verdicts on the installed toolchain, so both, and anything ordered after them, are always
//! re-evaluated, except in a baseline replay: an audit summary re-evaluates the frozen scope
//! against its baseline, and that replay is keyed to its own complete program, which audits of
//! one candidate under different theories, witnesses or fixed points share.

use crate::audit::Routed;
use crate::{Prepared, evaluate_obligations, plan_for};
use plumb_domain::{Disposition, Factor, Finding};
use plumb_evaluate::compare::{ComparisonMemo, Factors};
use plumb_evaluate::lean::LeanEvidence;
use plumb_evaluate::linalg::CertificateSession;
use plumb_syntax::ir::{ElaboratedProgram, LoadedArtifact};
use plumb_syntax::span::FileId;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

pub const CHECKED_MODULE_SCHEMA: &str = "plumb.checked_module/v1";
const MODULE_INTERFACE_TAG: &str = "plumb.module_interface/v1";
const MODULE_CONTEXT_TAG: &str = "plumb.module_context/v1";
const REPLAY_CONTEXT_TAG: &str = "plumb.baseline_replay_context/v1";

/// Upstream kernel results and factors to reuse instead of re-evaluating, keyed by obligation id.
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

/// Kernel results of claims and fits, and the factors they emit, before the dependency merge.
#[derive(Debug, Clone, Default)]
pub struct Captured {
    pub findings: BTreeMap<String, Finding>,
    pub factors: BTreeMap<String, Factor>,
}

impl Captured {
    pub(crate) fn record(&mut self, name: &str, finding: &Finding, factors: &Factors) {
        self.findings.insert(name.to_owned(), finding.clone());
        for (id, factor) in factors.iter().filter(|(_, f)| f.fit == name) {
            self.factors.insert(id.clone(), Factor::clone(factor));
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CheckedObligation {
    /// SHA-256 of the obligation's canonical elaborated form; seeding requires the importer's
    /// elaboration of the same obligation to match it.
    pub item_sha256: String,
    /// The kernel result, without upstream assumptions or discharges.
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

pub(crate) fn sha256_hex(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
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

pub struct ModuleCacheKeyInput<'a> {
    pub build_id: &'a str,
    pub std_lock_sha256: &'a str,
    pub module: &'a str,
    pub source_sha256: &'a str,
    pub data: &'a BTreeMap<String, Option<String>>,
    pub imports: &'a BTreeMap<String, String>,
    pub context_sha256: &'a str,
}

pub fn module_cache_key(input: &ModuleCacheKeyInput<'_>) -> String {
    let bytes = serde_json::to_vec(&(
        CHECKED_MODULE_SCHEMA,
        input.build_id,
        input.std_lock_sha256,
        input.module,
        input.source_sha256,
        input.data,
        input.imports,
        input.context_sha256,
    ))
    .expect("module cache key fields serialize");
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

/// Hash of everything in the importing program that a claim or fit kernel may read: the
/// canonical form of every elaborated item (with the bytes of every data artifact), imports and
/// symbol origins, the audit fields of the program, and `selection`, the run's audit theory,
/// scope, witness and fix. Only the claims and comparisons declared in the entry module are left
/// out: no kernel of an imported claim or fit reads them, and no other item can name them in a
/// way the kernel evaluates. Entry definitions stay in, because a hashed item such as a
/// `correlated` covariance refers to a definition by name only.
pub fn context_sha256(prepared: &Prepared, selection: &str) -> String {
    let program = &prepared.program;
    let p = &program.resolved;
    let entry = |file: FileId| prepared.entry_files.contains(&file);
    let mut skipped = BTreeSet::new();
    skipped.extend(
        p.claims
            .values()
            .filter(|c| entry(c.span.file))
            .map(|c| format!("claim:{}", c.name)),
    );
    skipped.extend(
        p.compares
            .values()
            .filter(|c| entry(c.span.file))
            .map(|c| format!("compare:{}", c.name)),
    );
    let items: BTreeMap<&str, String> = program
        .canonical_items
        .iter()
        .filter(|(key, _)| !skipped.contains(*key))
        .map(|(key, text)| (key.as_str(), sha256_hex(text.as_bytes())))
        .collect();
    let module_imports: BTreeMap<&str, BTreeSet<&str>> = p
        .module_imports
        .iter()
        .map(|(module, imports)| {
            (
                module.as_str(),
                imports.iter().map(|(name, _)| name.as_str()).collect(),
            )
        })
        .collect();
    let candidate_grants: Vec<_> = p
        .candidate_grants
        .iter()
        .filter(|(span, _)| !entry(span.file))
        .collect();
    let bytes = serde_json::to_vec(&(
        MODULE_CONTEXT_TAG,
        items,
        &p.imports,
        &p.import_items,
        &p.symbol_origins,
        module_imports,
        &p.audit_scope,
        &p.audit_obligation_scopes,
        &p.candidate_files,
        candidate_grants,
        p.entry_is_std(),
        p.backend_point,
        selection,
    ))
    .expect("context fields serialize");
    sha256_hex(&bytes)
}

/// Evaluates the requested upstream claims and fits inside the importing program and returns,
/// per declaring file, the kernel results that do not depend on a comparison, a Lean proof or an
/// obligation that did not run. `seeds` are reused checked modules of other files.
pub fn check_upstream(
    prepared: &Prepared,
    requests: &BTreeMap<FileId, BTreeMap<String, String>>,
    seeds: &Seeds,
    memo: &CertificateSession,
) -> BTreeMap<FileId, ModuleResults> {
    let program = &prepared.program;
    let roots: BTreeSet<String> = requests
        .values()
        .flat_map(|ids| ids.keys().cloned())
        .collect();
    let plan = plan_for(program, &roots);
    let mut captured = Captured::default();
    evaluate_obligations(
        program,
        &LeanEvidence::new(),
        &plan,
        &ComparisonMemo::new(memo),
        &mut Factors::new(),
        &mut Routed::new(),
        seeds,
        Some(&mut captured),
    );
    let (order, deps) = &plan;
    let mut sound = BTreeSet::new();
    for id in order {
        let evaluated = captured
            .findings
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
    let mut out: BTreeMap<FileId, ModuleResults> = BTreeMap::new();
    for (file, ids) in requests {
        let results = out.entry(*file).or_default();
        for (id, item_sha256) in ids {
            if !sound.contains(id) {
                continue;
            }
            results.obligations.insert(
                id.clone(),
                CheckedObligation {
                    item_sha256: item_sha256.clone(),
                    finding: captured.findings[id].clone(),
                },
            );
            for (factor_id, factor) in captured.factors.iter().filter(|(_, f)| f.fit == *id) {
                results.factors.insert(factor_id.clone(), factor.clone());
            }
        }
    }
    out
}

/// The scope blocks evaluated against a scope's baseline theory, kept only when no superseding
/// observation rerouted a block.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BaselineReplay {
    pub findings: BTreeMap<String, Finding>,
}

/// Stored baseline replays, looked up by the hash of their replay program.
pub trait ReplayMemo {
    fn replay(&self, context_sha256: &str) -> Option<Arc<BaselineReplay>>;
}

/// The baseline replays of one run: reused from a memo or evaluated and kept for it.
#[derive(Default)]
pub struct ReplaySession<'a> {
    memo: Option<&'a dyn ReplayMemo>,
    fresh: RefCell<BTreeMap<String, Arc<BaselineReplay>>>,
    reused: Cell<usize>,
}

impl<'a> ReplaySession<'a> {
    pub fn new(memo: &'a dyn ReplayMemo) -> Self {
        Self {
            memo: Some(memo),
            ..Self::default()
        }
    }

    pub fn take_fresh(&self) -> BTreeMap<String, Arc<BaselineReplay>> {
        self.fresh.take()
    }

    pub fn reused(&self) -> usize {
        self.reused.get()
    }

    pub(crate) fn replay(
        &self,
        program: &ElaboratedProgram,
        plan: &crate::ObligationPlan,
        baseline: &str,
        evaluate: impl FnOnce() -> (BTreeMap<String, Finding>, Routed),
    ) -> (Arc<BaselineReplay>, Routed) {
        let context = self
            .memo
            .and_then(|_| replay_context_sha256(program, plan, baseline));
        if let Some((memo, context)) = self.memo.zip(context.as_deref())
            && let Some(replay) = memo.replay(context)
        {
            self.reused.set(self.reused.get() + 1);
            return (replay, Routed::new());
        }
        let (findings, routes) = evaluate();
        let replay = Arc::new(BaselineReplay { findings });
        if let Some(context) = context
            && routes.is_empty()
        {
            self.fresh.borrow_mut().insert(context, Arc::clone(&replay));
        }
        (replay, routes)
    }
}

/// Hash of everything a baseline replay reads: the canonical form of every item of the replay
/// program, recomputed after its scope blocks face `baseline`, the program fields those items
/// leave out, and the typer's subscript lengths. The other elaborated tables derive from tables,
/// artifacts, releases and observables, never from comparisons. `None` when the replay plan
/// holds a Lean claim or a data artifact did not load, since a canonical artifact names only
/// its pinned hash.
fn replay_context_sha256(
    program: &ElaboratedProgram,
    (order, _): &crate::ObligationPlan,
    baseline: &str,
) -> Option<String> {
    let p = &program.resolved;
    let lean = order.iter().any(|id| {
        p.claims
            .get(id)
            .is_some_and(|c| c.method.name.text == "lean")
    });
    let unloaded = program.artifacts.values().any(|artifact| {
        matches!(
            artifact,
            LoadedArtifact::HashHole
                | LoadedArtifact::MissingBytes { .. }
                | LoadedArtifact::HashMismatch { .. }
                | LoadedArtifact::Invalid { .. }
        )
    });
    if lean || unloaded {
        return None;
    }
    let items: BTreeMap<String, String> =
        plumb_syntax::elab::canonical_items(p, &program.artifacts)
            .into_iter()
            .map(|(key, text)| (key, sha256_hex(text.as_bytes())))
            .collect();
    let module_imports: BTreeMap<&str, BTreeSet<&str>> = p
        .module_imports
        .iter()
        .map(|(module, imports)| {
            (
                module.as_str(),
                imports.iter().map(|(name, _)| name.as_str()).collect(),
            )
        })
        .collect();
    let candidate_grants: Vec<_> = p.candidate_grants.iter().collect();
    let subscript_lengths: Vec<_> = program.subscript_lengths.iter().collect();
    let bytes = serde_json::to_vec(&(
        REPLAY_CONTEXT_TAG,
        baseline,
        items,
        &p.imports,
        &p.import_items,
        &p.symbol_origins,
        module_imports,
        &p.audit_scope,
        &p.audit_obligation_scopes,
        &p.candidate_files,
        candidate_grants,
        &p.entry_obligations,
        p.entry_is_std(),
        p.backend_point,
        subscript_lengths,
    ))
    .expect("replay context fields serialize");
    Some(sha256_hex(&bytes))
}
