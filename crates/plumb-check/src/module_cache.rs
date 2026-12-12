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
//! against its baseline on the program the referee loads without the candidate, and that replay
//! is keyed to the closed projection it ran on, which audits of different candidates, theories,
//! witnesses or fixed points share.

use crate::audit::Routed;
use crate::{Prepared, evaluate_obligations, plan_for};
use plumb_domain::{Disposition, Factor, Finding};
use plumb_evaluate::compare::{ComparisonMemo, Factors};
use plumb_evaluate::lean::LeanEvidence;
use plumb_evaluate::linalg::CertificateSession;
use plumb_syntax::ir::{
    ElaboratedProgram, LoadedArtifact, ObservableShape, ResolvedProgram, SymbolId, symbol_id,
};
use plumb_syntax::span::FileId;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

pub const CHECKED_MODULE_SCHEMA: &str = "plumb.checked_module/v1";
const MODULE_INTERFACE_TAG: &str = "plumb.module_interface/v1";
const MODULE_CONTEXT_TAG: &str = "plumb.module_context/v1";
const REPLAY_CONTEXT_TAG: &str = "plumb.baseline_replay_context/v2";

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
        &p.audit_theory,
        (&p.audit_obligation_scopes, &p.audit_comparisons),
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
/// observation rerouted a block or refused to.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BaselineReplay {
    pub findings: BTreeMap<String, Finding>,
}

/// Stored baseline replays, looked up by the hash of their closed replay program.
pub trait ReplayMemo {
    fn replay(&self, context_sha256: &str) -> Option<Arc<BaselineReplay>>;
    /// The module a loaded file holds and, outside the sealed standard library, the hash of its
    /// text; `None` for a file the memo cannot name.
    fn file_identity(&self, file: FileId) -> Option<String>;
}

/// The baseline replays of one run: reused from a memo or evaluated and kept for it.
#[derive(Default)]
pub struct ReplaySession<'a> {
    memo: Option<&'a dyn ReplayMemo>,
    fresh: RefCell<BTreeMap<String, Arc<BaselineReplay>>>,
    reused: Cell<usize>,
}

/// Findings and routes of one evaluation of a replay plan.
pub(crate) type ReplayRun = (BTreeMap<String, Finding>, Routed);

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

    /// Replays `plan` on `program`, whose scope blocks face `baseline`. With a memo, a replay
    /// whose reached inputs close over the referee runs on that closed projection, is reused
    /// under its hash and is kept when no block was rerouted; any other replay runs on the full
    /// program and is never kept.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn replay(
        &self,
        program: &ElaboratedProgram,
        plan: &crate::ObligationPlan,
        routing_only: &BTreeSet<String>,
        baseline: &str,
        memo: &ComparisonMemo,
        seeds: &Seeds,
        run: impl Fn(&ElaboratedProgram, &ComparisonMemo, &Seeds) -> ReplayRun,
    ) -> (Arc<BaselineReplay>, Routed) {
        let full = || {
            let (findings, routes) = run(program, memo, seeds);
            (Arc::new(BaselineReplay { findings }), routes)
        };
        let Some((store, (projected, context))) = self.memo.and_then(|store| {
            Some((
                store,
                project(program, plan, routing_only, baseline, store)?,
            ))
        }) else {
            return full();
        };
        let own = || ComparisonMemo::new(memo.certificates);
        if let Some(replay) = store
            .replay(&context)
            .or_else(|| self.fresh.borrow().get(&context).cloned())
        {
            #[cfg(debug_assertions)]
            assert_same_replay(
                &run(program, &own(), seeds),
                &(replay.findings.clone(), Routed::new()),
            );
            self.reused.set(self.reused.get() + 1);
            return (replay, Routed::new());
        }
        let (findings, routes) = run(&projected, &own(), &Seeds::default());
        let rerouted = !routes.is_empty()
            || findings
                .values()
                .any(|f| f.measures.contains_key("supersession.refused"));
        if rerouted {
            return full();
        }
        #[cfg(debug_assertions)]
        assert_same_replay(
            &run(program, &own(), seeds),
            &(findings.clone(), Routed::new()),
        );
        let replay = Arc::new(BaselineReplay { findings });
        self.fresh.borrow_mut().insert(context, Arc::clone(&replay));
        (replay, routes)
    }
}

#[cfg(debug_assertions)]
fn assert_same_replay(full: &ReplayRun, projected: &ReplayRun) {
    let routes = |run: &ReplayRun| format!("{:?}", run.1);
    assert!(
        full.0 == projected.0 && routes(full) == routes(projected),
        "a closed baseline replay differs from the full program's"
    );
}

/// Item kinds a candidate or an unreached import may declare without changing a replay: no
/// evaluator selects them across the program by anything a reached item can match, except as
/// checked in `project`.
const INERT_KINDS: [&str; 9] = [
    "assumption",
    "assumption_bundle",
    "bridge",
    "claim",
    "def",
    "mixin",
    "observable",
    "role",
    "theory",
];

/// The replay program restricted to what the referee loads on its own, and the hash of
/// everything the replay reads from it. `None` when an unreached item could still be selected,
/// candidate provenance is reached, the plan holds a Lean claim or leaves the projection, or a
/// reached artifact did not load: such a replay runs on the full program and is never kept.
fn project(
    program: &ElaboratedProgram,
    (order, deps): &crate::ObligationPlan,
    routing_only: &BTreeSet<String>,
    baseline: &str,
    store: &dyn ReplayMemo,
) -> Option<(ElaboratedProgram, String)> {
    let p = &program.resolved;
    if p.referee_symbols.is_empty() {
        return None;
    }
    let refereed = |key: &str| {
        p.symbol_origins
            .get(key)
            .is_some_and(|origin| p.referee_symbols.contains(origin))
    };
    let items = p.declared_items();
    let referee_files: BTreeSet<FileId> = items
        .iter()
        .filter(|(_, key, _)| refereed(key))
        .filter_map(|(_, _, span)| span.map(|s| s.file))
        .collect();
    // Units come only from the prelude and canonical items carry each one in full. A bridge
    // also needs a reached theory, so a candidate theory's inherited arms stay out.
    let (kept, dropped): (Vec<_>, Vec<_>) = items.iter().partition(|(kind, key, span)| {
        *kind == "unit"
            || match p.symbol_origins.get(*key) {
                Some(origin) => p.referee_symbols.contains(origin),
                None => span.is_some_and(|s| referee_files.contains(&s.file)),
            } && (*kind != "bridge" || refereed(&p.bridges[*key].theory))
    });
    let kept_items: BTreeSet<(&str, &str)> =
        kept.iter().map(|(kind, key, _)| (*kind, *key)).collect();
    let mut kept_keys: BTreeSet<&str> = kept.iter().map(|(_, key, _)| *key).collect();
    // Fit views have synthetic axis manifests with no standalone declaration.
    for (name, shape) in &program.observable_shapes {
        if kept_items.contains(&("observable", name.as_str()))
            && let ObservableShape::Vector { axes, .. } = shape
            && !p.artifacts.contains_key(axes)
        {
            kept_keys.insert(axes);
        }
    }
    let kept_files: BTreeSet<FileId> = kept
        .iter()
        .filter(|(kind, _, _)| *kind != "unit")
        .filter_map(|(_, _, span)| span.map(|s| s.file))
        .collect();
    let kept_origins: BTreeSet<&SymbolId> = kept_keys
        .iter()
        .filter_map(|key| p.symbol_origins.get(*key))
        .collect();
    let kept_modules: BTreeSet<&str> = kept_origins.iter().map(|(m, _)| m.as_str()).collect();
    let theory_symbols: BTreeSet<SymbolId> = kept
        .iter()
        .filter(|(kind, _, _)| *kind == "theory")
        .map(|(_, key, _)| symbol_id(p, key))
        .collect();
    let role_leaves: BTreeSet<String> = kept
        .iter()
        .filter(|(kind, _, _)| *kind == "role")
        .map(|(_, key, _)| role_leaf(p, key))
        .collect();

    let candidate = kept_files.iter().any(|f| p.candidate_files.contains(f))
        || p.candidate_grants
            .keys()
            .any(|s| kept_files.contains(&s.file))
        || kept_keys
            .iter()
            .filter_map(|key| p.theories.get(*key))
            .any(|t| {
                t.member_mixins
                    .values()
                    .any(|origin| p.candidate_files.contains(&origin.site.file))
            });
    let lean = order.iter().any(|id| {
        p.claims
            .get(id)
            .is_some_and(|c| c.method.name.text == "lean")
    });
    let obligation_kinds = ["claim", "fit", "compare", "open"];
    let unplanned = order.iter().any(|id| {
        !obligation_kinds
            .iter()
            .any(|kind| kept_items.contains(&(*kind, id.as_str())))
    });
    let unloaded = kept_keys.iter().any(|key| {
        matches!(
            program.artifacts.get(*key),
            Some(
                LoadedArtifact::HashHole
                    | LoadedArtifact::MissingBytes { .. }
                    | LoadedArtifact::HashMismatch { .. }
                    | LoadedArtifact::Invalid { .. }
            )
        )
    });
    let selectable = dropped.iter().any(|(kind, key, _)| {
        let origin = p.symbol_origins.get(*key);
        !INERT_KINDS.contains(kind)
            || origin.is_some_and(|o| kept_origins.contains(o))
            || match *kind {
                "observable" => origin.is_some_and(|(m, _)| kept_modules.contains(m.as_str())),
                "role" => role_leaves.contains(&role_leaf(p, key)),
                "bridge" => {
                    let bridge = &p.bridges[*key];
                    let own = (symbol_id(p, &bridge.name).0, bridge.theory.clone());
                    theory_symbols.contains(&symbol_id(p, &bridge.theory))
                        || theory_symbols.contains(&own)
                }
                _ => false,
            }
    });
    if candidate || lean || unplanned || unloaded || selectable {
        return None;
    }
    let files: BTreeMap<u32, String> = kept_files
        .iter()
        .map(|file| Some((file.0, store.file_identity(*file)?)))
        .collect::<Option<_>>()?;

    let mut projected = program.clone();
    let q = &mut projected.resolved;
    q.retain_items(|kind, key| kept_items.contains(&(kind, key)));
    if q.has_def_guards() != p.has_def_guards() {
        return None;
    }
    q.symbol_origins.retain(|key, origin| {
        kept_keys.contains(key.as_str()) || p.referee_symbols.contains(origin)
    });
    q.entry_obligations = order.iter().cloned().collect();
    q.audit_comparisons
        .retain(|id| kept_keys.contains(id.as_str()));
    q.audit_obligation_scopes
        .retain(|id, _| kept_keys.contains(id.as_str()));
    q.candidate_files.clear();
    q.candidate_grants.clear();
    q.imports.clear();
    q.import_items.clear();
    let mut modules: BTreeSet<&str> = kept_modules.clone();
    let mut todo: Vec<&str> = modules.iter().copied().collect();
    while let Some(module) = todo.pop() {
        for (target, _) in p.module_imports.get(module).into_iter().flatten() {
            if modules.insert(target) {
                todo.push(target);
            }
        }
    }
    q.module_imports
        .retain(|module, _| modules.contains(module.as_str()));
    projected.subscript_lengths.retain(|(within, at), _| {
        kept_files.contains(&at.file) && within.is_none_or(|w| kept_files.contains(&w.file))
    });
    projected
        .typed_tables
        .retain(|key, _| kept_keys.contains(key.as_str()));
    projected
        .asymmetric_decimals
        .retain(|key, _| kept_keys.contains(key.as_str()));
    projected
        .releases
        .retain(|id, _| p.referee_symbols.contains(id));
    projected
        .axes_identity
        .retain(|key, _| kept_keys.contains(key.as_str()));
    projected
        .artifacts
        .retain(|key, _| kept_keys.contains(key.as_str()));
    projected.artifact_provenance.retain(|sha, _| {
        projected
            .artifacts
            .values()
            .any(|art| art.file_sha256() == Some(sha.as_str()))
    });
    projected
        .observable_shapes
        .retain(|key, _| kept_keys.contains(key.as_str()));
    projected
        .axes_roles
        .retain(|key, _| kept_keys.contains(key.as_str()));
    projected.expectations.clear();
    projected.canonical_items =
        plumb_syntax::elab::canonical_items(&projected.resolved, &projected.artifacts);

    let q = &projected.resolved;
    let items: BTreeMap<&str, String> = projected
        .canonical_items
        .iter()
        .map(|(key, text)| (key.as_str(), sha256_hex(text.as_bytes())))
        .collect();
    let scopes: Vec<&str> = q.active_scopes().map(|s| s.name.as_str()).collect();
    let tables = sha256_hex(
        format!(
            "{:?}",
            (
                &q.module_imports,
                &projected.subscript_lengths,
                &projected.typed_tables,
                &projected.asymmetric_decimals,
                &projected.releases,
                &projected.axes_identity,
                &projected.observable_shapes,
                &projected.axes_roles,
            )
        )
        .as_bytes(),
    );
    let bytes = serde_json::to_vec(&(
        REPLAY_CONTEXT_TAG,
        baseline,
        &q.audit_scope,
        scopes,
        q.backend_point,
        q.entry_is_std(),
        order,
        deps,
        routing_only,
        items,
        &q.symbol_origins,
        (&q.audit_obligation_scopes, &q.audit_comparisons),
        &q.referee_symbols,
        &projected.artifact_provenance,
        files,
        tables,
    ))
    .expect("replay context fields serialize");
    let context = sha256_hex(&bytes);
    projected.ir_sha256.clone_from(&context);
    Some((projected, context))
}

fn role_leaf(p: &ResolvedProgram, key: &str) -> String {
    let name = p.symbol_origins.get(key).map_or(key, |(_, name)| name);
    plumb_syntax::ast::role_leaf(name).to_ascii_lowercase()
}
