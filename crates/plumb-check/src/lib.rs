use self::audit::AuditMode;
use plumb_evaluate::ledger::{discharge_suppliers, own_obligation_ledger};
#[doc(hidden)]
pub mod audit;
mod audit_summary;
mod goals;
pub mod inspect;
pub mod lineage;
pub mod module_cache;

use plumb_domain::data::fits;
use plumb_domain::{
    ArtifactStore, AssumptionLedger, AuditBody, CoverageMatrix, Disposition, ExecutionState,
    Finding, Outcome, PremiseAdmissibility, RefusalReason, ScopeId, ScopeNote, UnassessedReason,
};
use plumb_evaluate::claims::evaluate_claim;
use plumb_evaluate::compare::{ComparisonMemo, evaluate_compare_with_memo};
use plumb_evaluate::graph::{check_cycles, derived_upstreams};
use plumb_evaluate::lean::{LeanEvidence, evaluate_lean_claim};
use plumb_evaluate::linalg::CertificateSession;
use plumb_evaluate::roles::{
    compare_carries_ontology, effective_theory_grants, standalone_bridge_grants,
};
use plumb_syntax::ast::{ItemKind, Member, Module};
use plumb_syntax::diag::{Code, Diagnostic, Severity};
use plumb_syntax::elab::{
    ArtifactLookup, DeclaredJudges, DefDimensions, check_epistemics, recheck_parity_compares,
    sort_diagnostics,
};
use plumb_syntax::ir::{ElaboratedProgram, ResolvedProgram, expectation_matches, symbol_id};
use plumb_syntax::parser::{Parse, UnitSymbols};
use plumb_syntax::resolve::{WitnessScope, resolve_program, std_modules};
use plumb_syntax::span::FileId;
use plumb_syntax::span::{SourceFile, Spanned};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

#[derive(Debug, Clone, Default)]
pub struct MemoryStore {
    /// Bytes by digest, and whether those bytes have already been verified against that digest.
    blobs: BTreeMap<String, (Arc<[u8]>, bool)>,
    paths: BTreeMap<String, String>,
    /// FITS decodings made while validating the bytes of a digest, so elaboration need not repeat them.
    fits: BTreeMap<(String, fits::Config), (fits::Data, usize)>,
}

impl MemoryStore {
    pub fn insert(&mut self, sha256: impl Into<String>, bytes: impl Into<Arc<[u8]>>) {
        self.put(sha256.into(), bytes.into(), false);
    }

    /// FITS decodings belong to the bytes they were made from, so new bytes drop them.
    fn put(&mut self, sha256: String, bytes: Arc<[u8]>, verified: bool) {
        self.fits.retain(|(sha, _), _| *sha != sha256);
        self.blobs.insert(sha256, (bytes, verified));
    }

    /// Pins `path` to the SHA-256 of `bytes`, computed here so that readers need not hash them
    /// again, and returns it.
    pub fn insert_hashed(
        &mut self,
        path: impl Into<String>,
        bytes: impl Into<Arc<[u8]>>,
    ) -> String {
        let bytes = bytes.into();
        let sha = module_cache::sha256_hex(&bytes);
        self.paths.insert(path.into(), sha.clone());
        self.put(sha.clone(), bytes, true);
        sha
    }

    pub fn pin_path(&mut self, path: impl Into<String>, sha256: impl Into<String>) {
        self.paths.insert(path.into(), sha256.into());
    }

    pub fn insert_path(
        &mut self,
        path: impl Into<String>,
        sha256: impl Into<String>,
        bytes: impl Into<Arc<[u8]>>,
    ) {
        let sha = sha256.into();
        self.paths.insert(path.into(), sha.clone());
        self.put(sha, bytes.into(), false);
    }

    #[doc(hidden)]
    pub fn insert_verified_path(
        &mut self,
        path: impl Into<String>,
        sha256: impl Into<String>,
        bytes: impl Into<Arc<[u8]>>,
    ) {
        let sha = sha256.into();
        self.paths.insert(path.into(), sha.clone());
        self.put(sha, bytes.into(), true);
    }

    pub fn remove_path(&mut self, path: &str) -> Option<String> {
        self.paths.remove(path)
    }

    pub fn remove_bytes(&mut self, sha256: &str) -> Option<Vec<u8>> {
        self.fits.retain(|(sha, _), _| sha != sha256);
        self.blobs.remove(sha256).map(|(bytes, _)| bytes.to_vec())
    }

    /// Keeps FITS decodings of the bytes stored for `sha256`, once those bytes are verified
    /// against it.
    #[doc(hidden)]
    pub fn keep_fits(
        &mut self,
        sha256: &str,
        decoded: impl IntoIterator<Item = (fits::Config, (fits::Data, usize))>,
    ) {
        if !self.digest_verified(sha256) {
            return;
        }
        self.fits.extend(
            decoded
                .into_iter()
                .map(|(cfg, data)| ((sha256.to_owned(), cfg), data)),
        );
    }

    #[doc(hidden)]
    pub fn shared_bytes(&self, sha256: &str) -> Option<&Arc<[u8]>> {
        self.blobs.get(sha256).map(|(bytes, _)| bytes)
    }

    pub fn extend_from(&mut self, other: &MemoryStore) {
        self.paths
            .extend(other.paths.iter().map(|(k, v)| (k.clone(), v.clone())));
        for (sha, (bytes, verified)) in &other.blobs {
            self.put(sha.clone(), Arc::clone(bytes), *verified);
        }
        self.fits
            .extend(other.fits.iter().map(|(k, v)| (k.clone(), v.clone())));
    }

    pub fn path_pins(&self) -> &BTreeMap<String, String> {
        &self.paths
    }
}

impl ArtifactStore for MemoryStore {
    fn bytes(&self, sha256: &str) -> Option<&[u8]> {
        self.blobs.get(sha256).map(|(bytes, _)| &**bytes)
    }

    fn digest_verified(&self, sha256: &str) -> bool {
        self.blobs
            .get(sha256)
            .is_some_and(|(_, verified)| *verified)
    }

    fn sha256_for_path(&self, path: &str) -> Option<&str> {
        self.paths.get(path).map(String::as_str)
    }

    fn fits(&self, sha256: &str, cfg: &fits::Config) -> Option<(fits::Data, usize)> {
        self.fits.get(&(sha256.to_owned(), cfg.clone())).cloned()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Report {
    #[serde(
        default,
        skip_serializing_if = "BTreeMap::is_empty",
        deserialize_with = "plumb_domain::provenance::deserialize_provenance"
    )]
    pub artifact_provenance: BTreeMap<String, plumb_domain::ArtifactProvenance>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub backend_point: Option<plumb_domain::verdict::BackendPoint>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub audit_summary: Option<plumb_domain::AuditSummary>,
    pub axiom_summary: plumb_domain::AxiomSummary,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub open_goals: Vec<plumb_domain::OpenGoal>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub scope_id: Option<ScopeId>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub scope_notes: BTreeMap<ScopeId, Vec<ScopeNote>>,
    pub diagnostics: Vec<Diagnostic>,
    pub findings: BTreeMap<String, Finding>,
    pub expectations: BTreeMap<String, bool>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub emitted: BTreeMap<String, plumb_domain::Factor>,
    pub coverage: CoverageMatrix,
    pub ir_sha256: String,
}

impl Report {
    pub fn to_audit_body(&self, scope_id: Option<ScopeId>) -> AuditBody {
        AuditBody {
            artifact_provenance: self.artifact_provenance.clone(),
            backend_point: self.backend_point.clone(),
            audit_summary: self.audit_summary.clone(),
            axiom_summary: self.axiom_summary.clone(),
            open_goals: self.open_goals.clone(),
            schema_version: "plumb.audit_body/v1".to_string(),
            ir_sha256: self.ir_sha256.clone(),
            scope_id: self.scope_id.clone().or(scope_id),
            scope_notes: self.scope_notes.clone(),
            coverage: self.coverage.clone(),
            findings: self.findings.clone(),
            expectations: self.expectations.clone(),
            emitted: self.emitted.clone(),
        }
    }
}

fn cached_std_modules() -> &'static BTreeMap<String, SourceFile> {
    static MODULES: std::sync::OnceLock<BTreeMap<String, SourceFile>> = std::sync::OnceLock::new();
    MODULES.get_or_init(std_modules)
}

pub fn check(sources: &[SourceFile], store: &dyn ArtifactStore) -> Report {
    check_with_modules(sources, cached_std_modules(), store)
}

pub fn check_with_modules(
    sources: &[SourceFile],
    library_sources: &BTreeMap<String, SourceFile>,
    store: &dyn ArtifactStore,
) -> Report {
    check_program(sources, library_sources, store, None)
}

pub fn check_with_modules_and_memo(
    sources: &[SourceFile],
    library: &BTreeMap<String, SourceFile>,
    store: &dyn ArtifactStore,
    memo: &dyn plumb_evaluate::linalg::CertificateMemo,
    version: &str,
) -> (Report, Vec<plumb_evaluate::linalg::SpdCertificate>) {
    let session = CertificateSession::new(memo, version);
    let report = match prepare(sources, library, store, None) {
        Ok(prepared) => check_with_memo(
            &prepared,
            &LeanEvidence::new(),
            None,
            &session,
            &module_cache::ReplaySession::default(),
        ),
        Err(errors) => empty_report(errors),
    };
    let certificates = session
        .take_fresh()
        .into_values()
        .map(Arc::unwrap_or_clone)
        .collect();
    (report, certificates)
}

pub fn audit_with_modules(
    sources: &[SourceFile],
    library_sources: &BTreeMap<String, SourceFile>,
    store: &dyn ArtifactStore,
    theory_name: &str,
    scope_name: &str,
    witness: Option<&BTreeMap<String, String>>,
) -> Report {
    audit_with_modules_and_fixed(
        sources,
        library_sources,
        store,
        theory_name,
        scope_name,
        witness,
        None,
    )
}

pub fn audit_with_modules_and_fixed(
    sources: &[SourceFile],
    library_sources: &BTreeMap<String, SourceFile>,
    store: &dyn ArtifactStore,
    theory_name: &str,
    scope_name: &str,
    witness: Option<&BTreeMap<String, String>>,
    fixed: Option<&BTreeMap<String, String>>,
) -> Report {
    let audit = audit::Audit {
        theory: theory_name,
        scope: scope_name,
        witness,
        fixed,
        mode: AuditMode::Search,
    };
    check_program(sources, library_sources, store, Some(&audit))
}

pub fn parity_point_with_modules(
    sources: &[SourceFile],
    library_sources: &BTreeMap<String, SourceFile>,
    store: &dyn ArtifactStore,
    theory_name: &str,
    scope_name: &str,
    point: &BTreeMap<String, String>,
) -> Report {
    let audit = audit::Audit {
        theory: theory_name,
        scope: scope_name,
        witness: Some(point),
        fixed: None,
        mode: AuditMode::Parity,
    };
    check_program(sources, library_sources, store, Some(&audit))
}

fn check_program(
    sources: &[SourceFile],
    library_sources: &BTreeMap<String, SourceFile>,
    store: &dyn ArtifactStore,
    audit: Option<&audit::Audit<'_>>,
) -> Report {
    match prepare(sources, library_sources, store, audit) {
        Ok(prepared) => check_with_lean_evidence(&prepared, &LeanEvidence::new(), audit),
        Err(diagnostics) => empty_report(diagnostics),
    }
}

/// Spans depend on the file ID. Keying by `(FileId, sha256)` avoids cloning full source text.
#[derive(Debug, Clone, Default)]
#[doc(hidden)]
pub struct ParseCache {
    symbols: UnitSymbols,
    files: BTreeMap<(FileId, [u8; 32]), Arc<Parse>>,
}

impl ParseCache {
    pub fn select_core(&mut self, core: Option<&SourceFile>) {
        let symbols = UnitSymbols::for_core(core);
        if symbols != self.symbols {
            self.files.clear();
        }
        self.symbols = symbols;
    }

    pub fn symbols(&self) -> &UnitSymbols {
        &self.symbols
    }

    #[doc(hidden)]
    pub fn get(&mut self, file: &SourceFile) -> Arc<Parse> {
        if let Some(idx) = file.id.0.checked_sub(plumb_stdlib::STD_FILE_ID_BASE)
            && let Some(&(_, _, embedded_text)) = plumb_stdlib::EMBEDDED_STD.get(idx as usize)
            && file.text == embedded_text
            && self.symbols.is_embedded()
        {
            static STD_PARSES: std::sync::OnceLock<Vec<std::sync::OnceLock<Arc<Parse>>>> =
                std::sync::OnceLock::new();
            let slots = STD_PARSES.get_or_init(|| {
                (0..plumb_stdlib::EMBEDDED_STD.len())
                    .map(|_| std::sync::OnceLock::new())
                    .collect()
            });
            return Arc::clone(
                slots[idx as usize].get_or_init(|| Arc::new(self.symbols.parse(file))),
            );
        }
        use sha2::{Digest, Sha256};
        let digest: [u8; 32] = Sha256::digest(file.text.as_bytes()).into();
        let key = (file.id, digest);
        if let Some(parsed) = self.files.get(&key) {
            return Arc::clone(parsed);
        }
        let parsed = Arc::new(self.symbols.parse(file));
        self.files.insert(key, Arc::clone(&parsed));
        parsed
    }

    pub fn extend_from(&mut self, other: &ParseCache) {
        if self.symbols != other.symbols {
            return;
        }
        self.files.extend(
            other
                .files
                .iter()
                .map(|(&key, parsed)| (key, Arc::clone(parsed))),
        );
    }
}

type ObligationPlan = (Vec<String>, BTreeMap<String, Vec<String>>);
#[doc(hidden)]
pub struct Prepared {
    pub program: ElaboratedProgram,
    fixed: BTreeMap<String, plumb_syntax::ast::Expr>,
    plan: ObligationPlan,
    entry_files: BTreeSet<FileId>,
    def_dims: DefDimensions,
    diagnostics: Vec<Diagnostic>,
    inline_audit: Option<(String, String)>,
    seeds: module_cache::Seeds,
}

impl Prepared {
    /// Reuses these upstream verdicts instead of re-evaluating the obligations they name.
    pub fn seed(&mut self, seeds: module_cache::Seeds) {
        self.seeds = seeds;
    }

    fn set_parity_point(
        &mut self,
        session: &mut ParitySession<'_>,
        audit: &audit::Audit<'_>,
    ) -> Result<(), Vec<Diagnostic>> {
        debug_assert!(audit.mode == AuditMode::Parity);
        let mut witness = BTreeMap::new();
        let symbols = UnitSymbols::from_units(&self.program.resolved.units);
        let diagnostics = audit.parse_inputs(&symbols, &mut witness, &mut BTreeMap::new());
        if has_errors(&diagnostics) {
            return Err(diagnostics);
        }
        let diagnostics = session.names.resolve(&mut witness);
        if has_errors(&diagnostics) {
            return Err(diagnostics);
        }
        let program = &mut self.program;
        let diagnostics = audit.instantiate(
            &mut program.resolved,
            &witness,
            &BTreeMap::new(),
            Some(&mut session.declared_judges),
        );
        if has_errors(&diagnostics) {
            return Err(diagnostics);
        }
        let diagnostics = check_cycles(&program.resolved);
        if has_errors(&diagnostics) {
            return Err(diagnostics);
        }
        let mut diagnostics = self.diagnostics.clone();
        recheck_parity_compares(
            program,
            &session.declared_judges,
            &mut self.def_dims,
            &mut diagnostics,
        );
        if has_errors(&diagnostics) {
            return Err(diagnostics);
        }
        check_witness_values_and_bounds(program, Some(audit), &witness, &BTreeMap::new())?;
        self.plan = obligation_plan(program);
        audit.check_required_domains(program, &self.plan.0)?;
        assign_fit_scopes(&mut program.resolved, &self.plan);
        Ok(())
    }

    pub fn obligation_order(&self) -> &[String] {
        &self.plan.0
    }
}

pub struct ParitySession<'a> {
    theory: &'a str,
    scope: &'a str,
    names: WitnessScope,
    declared_judges: DeclaredJudges,
    prepared: Option<Prepared>,
}

impl<'a> ParitySession<'a> {
    pub fn new(theory: &'a str, scope: &'a str) -> Self {
        Self {
            theory,
            scope,
            names: WitnessScope::default(),
            declared_judges: BTreeMap::new(),
            prepared: None,
        }
    }

    pub fn prepare_point(
        &mut self,
        parsed: &ParsedProgram,
        store: &dyn ArtifactStore,
        parameters: &BTreeMap<String, String>,
    ) -> Result<&Prepared, Vec<Diagnostic>> {
        let audit = audit::Audit {
            theory: self.theory,
            scope: self.scope,
            witness: Some(parameters),
            fixed: None,
            mode: AuditMode::Parity,
        };
        let prepared = match self.prepared.take() {
            Some(mut prepared) => {
                prepared.set_parity_point(self, &audit)?;
                prepared
            }
            None => {
                self.declared_judges.clear();
                parsed.prepare_with_witness_scope(store, Some(&audit), Some(self), false)?
            }
        };
        Ok(self.prepared.insert(prepared))
    }
}

#[doc(hidden)]
pub fn prepare(
    sources: &[SourceFile],
    library_sources: &BTreeMap<String, SourceFile>,
    store: &dyn ArtifactStore,
    audit: Option<&audit::Audit<'_>>,
) -> Result<Prepared, Vec<Diagnostic>> {
    ParsedProgram::read(
        sources,
        library_sources,
        audit.map(|a| a.scope),
        &mut ParseCache::default(),
    )?
    .prepare(store, audit)
}

pub struct ParsedProgram {
    entry_modules: Vec<Module>,
    entry_names: BTreeSet<String>,
    library_modules: BTreeMap<String, Module>,
    all_sources: Vec<SourceFile>,
    diagnostics: Vec<Diagnostic>,
    directive: Option<(String, String)>,
}

/// An editor has no selected case. Only a unique target supplies an implicit import.
#[doc(hidden)]
pub fn authoring_scope(entries: &[Module]) -> Option<&plumb_syntax::ast::Path> {
    let mut scopes = entries
        .iter()
        .flat_map(|m| &m.items)
        .filter_map(|item| match &item.kind {
            ItemKind::Audit { scope, .. } => Some(scope),
            _ => None,
        });
    let first = scopes.next()?;
    let name = first.dotted();
    scopes.all(|scope| scope.dotted() == name).then_some(first)
}

/// Resolve the same draft for the checker and editor. Each imported draft
/// needs its own lexical environment, even if a selective import omitted the hole.
#[doc(hidden)]
pub fn resolve_for_authoring(
    entries: &[Module],
    library: &BTreeMap<String, Module>,
    names: &BTreeSet<String>,
    scope: Option<&str>,
) -> (ResolvedProgram, Vec<Diagnostic>) {
    let incomplete = entries.iter().any(|m| !m.holes.is_empty());
    let implicit_scope = authoring_scope(entries).map(|name| name.dotted());
    let mut entries = std::borrow::Cow::Borrowed(entries);
    if !entries.is_empty()
        && let Some(scope) = scope.or(implicit_scope.as_deref())
        && let [owner] = audit::scope_owners(library, scope).as_slice()
        && !entries
            .iter()
            .flat_map(|m| &m.imports)
            .any(|i| i.path.dotted() == *owner && i.items.is_empty())
    {
        let span = plumb_syntax::span::Span::new(FileId(0), 0, 0);
        entries.to_mut()[0].imports.push(plumb_syntax::ast::Import {
            path: plumb_syntax::ast::Path::named(owner, span),
            items: Vec::new(),
            span,
        });
    }
    let (program, mut diagnostics) = resolve_program(&entries, library, names);
    if incomplete {
        diagnostics.extend(plumb_syntax::elab::hole_diagnostics(&program, &entries));
    }
    for (name, module) in library
        .iter()
        .filter(|(_, module)| !module.holes.is_empty())
    {
        let source = std::slice::from_ref(module);
        let (local, _) = resolve_program(source, library, &BTreeSet::from([name.clone()]));
        diagnostics.extend(plumb_syntax::elab::hole_diagnostics(&local, source));
    }
    (program, diagnostics)
}

impl ParsedProgram {
    pub fn entry_theory_members(&mut self, name: &str) -> Option<&mut Vec<Spanned<Member>>> {
        self.entry_modules
            .iter_mut()
            .flat_map(|module| &mut module.items)
            .find_map(|item| match &mut item.kind {
                ItemKind::Theory {
                    name: id, members, ..
                } if id.text == name => Some(members),
                _ => None,
            })
    }

    pub fn unauthorized_backend_scope(
        &self,
        scope: &str,
        provider: &str,
    ) -> Result<Option<String>, Vec<Diagnostic>> {
        use plumb_syntax::ast::{ScopeEntry, ScopePolicy};
        let mut owners = self
            .library_modules
            .iter()
            .flat_map(|(owner, module)| module.items.iter().map(move |item| (owner, item)))
            .filter_map(|(owner, item)| {
                matches!(&item.kind, ItemKind::Scope { name, .. } if name.dotted() == scope)
                    .then_some((owner, item.span))
            });
        let Some((owner, span)) = owners.next() else {
            return Ok(Some(scope.into()));
        };
        if owners.next().is_some() {
            return Ok(Some(scope.into()));
        }
        let import = plumb_syntax::ast::Import {
            path: plumb_syntax::ast::Path::named(owner, span),
            items: Vec::new(),
            span,
        };
        let (resolved, diagnostics) =
            audit::resolve_referee(&self.library_modules, import, ArtifactLookup::default());
        if has_errors(&diagnostics) {
            return Err(diagnostics);
        }
        let unauthorized = |name: &str| {
            resolved.scopes.get(name).is_none_or(|scope| {
                !scope.entries.iter().any(|entry| {
                    matches!(&entry.node, ScopeEntry::Policy(ScopePolicy::Backend(name))
                        if name == provider)
                })
            })
        };
        if unauthorized(scope) {
            return Ok(Some(scope.to_owned()));
        }
        Ok(resolved
            .scope_closure(scope)
            .into_iter()
            .find(|name| *name != scope && unauthorized(name))
            .map(str::to_owned))
    }

    pub fn read(
        sources: &[SourceFile],
        library_sources: &BTreeMap<String, SourceFile>,
        external_scope: Option<&str>,
        cache: &mut ParseCache,
    ) -> Result<Self, Vec<Diagnostic>> {
        let mut diagnostics = Vec::new();
        let mut has_error_item = false;
        let mut entry_modules = Vec::with_capacity(sources.len());
        let mut entry_names = BTreeSet::new();
        let mut all_sources: Vec<SourceFile> = sources.to_vec();
        let core = match sources {
            [file] if file.module() == Some("std.core") => Some(file),
            _ => library_sources.get("std.core"),
        };
        cache.select_core(core);

        for source in sources {
            if let Some(mod_name) = source.module() {
                entry_names.insert(mod_name.to_owned());
            }
            let parsed = cache.get(source);
            diagnostics.extend_from_slice(&parsed.diagnostics);
            if parsed
                .module
                .items
                .iter()
                .any(|item| matches!(item.kind, ItemKind::Error))
            {
                has_error_item = true;
            }
            entry_modules.push(parsed.module.clone());
        }

        let incomplete = entry_modules.iter().any(|m| !m.holes.is_empty());
        if !incomplete && (has_error_item || has_errors(&diagnostics)) {
            return Err(diagnostics);
        }

        let mut named = BTreeSet::new();
        let mut directives = entry_modules
            .iter()
            .flat_map(|m| &m.items)
            .filter_map(|item| {
                if let ItemKind::Audit {
                    theory,
                    scope,
                    experiment,
                } = &item.kind
                {
                    if let Some(experiment) = experiment {
                        if !named.insert(experiment.name.text.clone()) {
                            diagnostics.push(Diagnostic::syntax_error(
                                plumb_syntax::diag::Code::DuplicateDefinition,
                                experiment.name.span,
                                format!("duplicate audit `{}`", experiment.name.text),
                                "give each audit a distinct name",
                            ));
                        }
                        if external_scope.is_none() {
                            diagnostics.push(Diagnostic::syntax_error(
                                plumb_syntax::diag::Code::MissingClause,
                                experiment.name.span,
                                "select a named experiment to run",
                                "use `plumb audit <file> --case <name>`",
                            ));
                        }
                        return None;
                    }
                    Some((theory.dotted(), scope.dotted(), item.span))
                } else {
                    None
                }
            });
        let directive = directives.next();
        if let Some((_, _, span)) = directives.next() {
            return Err(vec![Diagnostic::syntax_error(
                plumb_syntax::diag::Code::DuplicateClause,
                span,
                "an audit entry selects one theory and frozen scope",
                "put each audit in its own entry module",
            )]);
        }
        if !named.is_empty()
            && let Some((_, _, span)) = &directive
        {
            return Err(vec![Diagnostic::syntax_error(
                plumb_syntax::diag::Code::DuplicateClause,
                *span,
                "a file with multiple experiments needs a name for every audit",
                "write `audit name: theory against scope`",
            )]);
        }
        if !incomplete && has_errors(&diagnostics) {
            return Err(diagnostics);
        }
        let audit = external_scope.is_some() || directive.is_some();
        let mut pending: BTreeSet<_> = entry_modules
            .iter()
            .flat_map(|m| &m.imports)
            .map(|i| i.path.dotted())
            .collect();
        pending.insert("std.core".into());
        if audit {
            // Audits must diagnose malformed pinned helpers, locate scopes independent
            // of entry imports, and protect the entire std namespace against shadowing.
            pending.extend(library_sources.keys().cloned());
        }
        let mut library_modules = BTreeMap::new();
        while let Some(mod_name) = pending.pop_first() {
            if entry_names.contains(&mod_name) || library_modules.contains_key(&mod_name) {
                continue;
            }
            let Some(lib_src) = library_sources.get(&mod_name) else {
                continue;
            };
            let parsed = cache.get(lib_src);
            diagnostics.extend_from_slice(&parsed.diagnostics);
            pending.extend(parsed.module.imports.iter().map(|i| i.path.dotted()));
            if parsed
                .module
                .items
                .iter()
                .any(|item| matches!(item.kind, ItemKind::Error))
            {
                has_error_item = true;
            }
            library_modules.insert(mod_name, parsed.module.clone());
            all_sources.push(lib_src.clone());
        }

        for module in entry_modules.iter().chain(library_modules.values()) {
            if let Some(study) = &module.study
                && let Err(error) = lineage::Study::resolve(study)
            {
                diagnostics.push(*error);
            }
        }

        let clean = !has_error_item && !has_errors(&diagnostics);
        if incomplete || library_modules.values().any(|m| !m.holes.is_empty()) {
            let (_, authoring) = resolve_for_authoring(
                &entry_modules,
                &library_modules,
                &entry_names,
                external_scope,
            );
            diagnostics.extend(authoring.into_iter().filter(|d| clean || d.hole.is_some()));
            sort_diagnostics(&mut diagnostics);
            return Err(diagnostics);
        }
        if !clean {
            return Err(diagnostics);
        }

        Ok(Self {
            entry_modules,
            entry_names,
            library_modules,
            all_sources,
            diagnostics,
            directive: directive.map(|(t, s, _)| (t, s)),
        })
    }

    pub fn prepare(
        &self,
        store: &dyn ArtifactStore,
        audit: Option<&audit::Audit<'_>>,
    ) -> Result<Prepared, Vec<Diagnostic>> {
        self.prepare_with_witness_scope(store, audit, None, false)
    }

    /// A named file check retains independent entry obligations just like an inline audit.
    pub fn prepare_entry_check(
        &self,
        store: &dyn ArtifactStore,
        audit: &audit::Audit<'_>,
    ) -> Result<Prepared, Vec<Diagnostic>> {
        self.prepare_with_witness_scope(store, Some(audit), None, true)
    }

    pub(crate) fn prepare_with_witness_scope(
        &self,
        store: &dyn ArtifactStore,
        audit: Option<&audit::Audit<'_>>,
        session: Option<&mut ParitySession<'_>>,
        entry_check: bool,
    ) -> Result<Prepared, Vec<Diagnostic>> {
        self.elaborate_program(store, audit, session, entry_check, None)
    }

    fn elaborate_program(
        &self,
        store: &dyn ArtifactStore,
        audit: Option<&audit::Audit<'_>>,
        mut session: Option<&mut ParitySession<'_>>,
        entry_check: bool,
        inspection_gaps: Option<&mut Vec<Diagnostic>>,
    ) -> Result<Prepared, Vec<Diagnostic>> {
        let Self {
            entry_modules,
            entry_names,
            library_modules,
            all_sources,
            diagnostics,
            directive,
        } = self;
        let mut diagnostics = diagnostics.clone();
        let mut entry_modules = entry_modules.clone();
        let inline = directive.as_ref().map(|(theory, scope)| audit::Audit {
            theory,
            scope,
            witness: None,
            fixed: None,
            mode: AuditMode::Search,
        });
        let include_entry_claims = entry_check || (audit.is_none() && inline.is_some());
        let audit = audit.or(inline.as_ref());
        let mut candidate_files = BTreeSet::new();
        let mut referee_symbols = BTreeSet::new();
        let artifacts = ArtifactLookup {
            store: Some(store),
            sources: all_sources,
        };
        let mut witness = BTreeMap::new();
        let mut fixed = BTreeMap::new();
        if let Some(audit) = audit {
            diagnostics.extend(audit.prepare(
                &mut entry_modules,
                library_modules,
                &mut candidate_files,
                &mut referee_symbols,
                (&mut witness, &mut fixed),
                artifacts,
            ));
            if has_errors(&diagnostics) {
                return Err(diagnostics);
            }
        }
        let witness_keys: BTreeSet<String> = witness.keys().cloned().collect();
        let mut external = std::mem::take(&mut witness);
        external.extend(std::mem::take(&mut fixed));
        let (mut resolved, mut resolve_diags) = plumb_syntax::resolve::resolve_with_witness(
            &entry_modules,
            library_modules,
            entry_names,
            &mut external,
            session.as_deref_mut().map(|session| &mut session.names),
            artifacts,
            &candidate_files,
        );
        for (name, expr) in external {
            if witness_keys.contains(&name) {
                witness.insert(name, expr);
            } else {
                fixed.insert(name, expr);
            }
        }
        diagnostics.append(&mut resolve_diags);
        if has_errors(&diagnostics) {
            return Err(diagnostics);
        }
        resolved.referee_symbols = referee_symbols;
        if let Some(audit) = audit {
            let claims = if include_entry_claims {
                resolved.entry_obligations.clone()
            } else {
                BTreeSet::new()
            };
            diagnostics.extend(audit.instantiate(
                &mut resolved,
                &witness,
                &fixed,
                session.map(|session| &mut session.declared_judges),
            ));
            resolved.entry_obligations.extend(claims);
            if has_errors(&diagnostics) {
                return Err(diagnostics);
            }
        }
        if !resolved.entry_obligations.is_empty() {
            let mut unpinned = BTreeSet::new();
            let missing_backend = inspection_gaps.unwrap_or(&mut diagnostics);
            for param in resolved.theories.values().flat_map(|theory| &theory.params) {
                if let Some(call) = &param.backend
                    && param.bounds.is_none()
                    && unpinned.insert(call.span)
                {
                    let backend = match &call.kind {
                        plumb_syntax::ast::ExprKind::Call { callee, .. } => callee.dotted(),
                        _ => String::new(),
                    };
                    let help = match backend.split_once('.').map(|(solver, _)| solver) {
                        Some("camb") => "run plumb audit with --camb and --camb-sha256",
                        Some("class" | "class_ede") => {
                            "run plumb audit with --class and --class-sha256"
                        }
                        _ => {
                            "run plumb audit with --class and --class-sha256, or --camb and --camb-sha256"
                        }
                    };
                    missing_backend.push(Diagnostic::syntax_error(
                        plumb_syntax::diag::Code::MissingClause,
                        call.span,
                        format!(
                            "parameter `{}` requires pinned backend evidence",
                            plumb_syntax::lower::declared_binding(&param.name.text)
                        ),
                        help,
                    ));
                }
            }
        }
        diagnostics.extend(check_cycles(&resolved));
        if has_errors(&diagnostics) {
            return Err(diagnostics);
        }

        let mut def_dims = DefDimensions::new();
        let (mut elaborated, mut elab_diags) =
            elaborate_with_dims(resolved, all_sources, store, &mut def_dims);
        diagnostics.extend(plumb_evaluate::roles::check_variant_relaxations(
            &elaborated,
        ));
        diagnostics.append(&mut elab_diags);
        if diagnostics.iter().any(|d| {
            d.severity == Severity::Error && d.code != plumb_syntax::diag::Code::InvalidDataArtifact
        }) {
            return Err(diagnostics);
        }

        check_witness(&elaborated, audit, &witness, &fixed)?;
        let plan = obligation_plan(&elaborated);
        if let Some(audit) = audit {
            audit.check_required_domains(&elaborated, &plan.0)?;
        }
        assign_fit_scopes(&mut elaborated.resolved, &plan);
        Ok(Prepared {
            fixed,
            def_dims,
            plan,
            entry_files: entry_modules
                .iter()
                .flat_map(|module| module.items.iter().map(|item| item.span.file))
                .collect(),
            program: elaborated,
            diagnostics,
            inline_audit: directive.clone(),
            seeds: module_cache::Seeds::default(),
        })
    }
}

/// Elaborate and check the premises that depend on the resulting role plans.
pub fn elaborate(
    resolved: ResolvedProgram,
    sources: &[SourceFile],
    store: &dyn ArtifactStore,
) -> (ElaboratedProgram, Vec<Diagnostic>) {
    elaborate_with_dims(resolved, sources, store, &mut DefDimensions::new())
}

fn elaborate_with_dims(
    resolved: ResolvedProgram,
    sources: &[SourceFile],
    store: &dyn ArtifactStore,
    def_dims: &mut DefDimensions,
) -> (ElaboratedProgram, Vec<Diagnostic>) {
    let (mut program, mut diagnostics) =
        plumb_syntax::elab::elaborate_with_dims(resolved, sources, store, def_dims);
    diagnostics.extend(plumb_evaluate::compare::check_emissions(&mut program));
    check_withholding(&program, &mut diagnostics);
    check_epistemics(
        &program,
        standalone_bridge_grants,
        compare_carries_ontology,
        &mut diagnostics,
    );
    sort_diagnostics(&mut diagnostics);
    (program, diagnostics)
}

fn check_withholding(program: &ElaboratedProgram, diags: &mut Vec<Diagnostic>) {
    let p = &program.resolved;
    for child in p
        .theories
        .values()
        .filter(|theory| !theory.without.is_empty())
    {
        let Some(parent) = child
            .extends
            .as_ref()
            .and_then(|(key, _)| p.theories.get(key))
        else {
            continue;
        };
        let available = effective_theory_grants(program, parent);
        for path in &child.without {
            let assumption = path.dotted();
            if p.assumptions.contains_key(&assumption)
                && !available.contains(&symbol_id(p, &assumption))
            {
                diags.push(Diagnostic::syntax_error(
                    Code::UnresolvedName,
                    path.span,
                    format!(
                        "cannot withhold `{assumption}`: theory `{}` does not grant it",
                        parent.name
                    ),
                    "withhold a premise from one of the parent's effective grants",
                ));
            }
        }
    }
}

fn check_witness(
    elaborated: &ElaboratedProgram,
    audit: Option<&audit::Audit<'_>>,
    witness: &BTreeMap<String, plumb_syntax::ast::Expr>,
    fixed: &BTreeMap<String, plumb_syntax::ast::Expr>,
) -> Result<(), Vec<Diagnostic>> {
    if elaborated
        .resolved
        .assumptions
        .values()
        .any(|a| a.discharging_claim().is_some())
    {
        let errors = plumb_evaluate::graph::discharge_cycles(elaborated);
        if !errors.is_empty() {
            return Err(errors);
        }
    }
    check_witness_values_and_bounds(elaborated, audit, witness, fixed)
}

fn check_witness_values_and_bounds(
    elaborated: &ElaboratedProgram,
    audit: Option<&audit::Audit<'_>>,
    witness: &BTreeMap<String, plumb_syntax::ast::Expr>,
    fixed: &BTreeMap<String, plumb_syntax::ast::Expr>,
) -> Result<(), Vec<Diagnostic>> {
    if let Err(diag) = plumb_evaluate::consistency::check_witness_values(elaborated, witness) {
        return Err(vec![*diag]);
    }
    if let Err(diag) = plumb_evaluate::consistency::check_witness_values(elaborated, fixed) {
        return Err(vec![*diag]);
    }
    if let Some(audit) = audit {
        if !fixed.is_empty() || !witness.is_empty() {
            let diagnostics = plumb_syntax::elab::check_audit_dimensions(
                elaborated,
                &elaborated.resolved.theories[audit.theory],
                fixed,
                witness,
            );
            if has_errors(&diagnostics) {
                return Err(diagnostics);
            }
        }
        audit.check_domain(elaborated, fixed, witness)?;
    }
    Ok(())
}

#[doc(hidden)]
pub fn check_with_lean_evidence(
    prepared: &Prepared,
    evidence: &LeanEvidence,
    audit: Option<&audit::Audit<'_>>,
) -> Report {
    check_with_memo(
        prepared,
        evidence,
        audit,
        &CertificateSession::default(),
        &module_cache::ReplaySession::default(),
    )
}
pub fn check_with_memo(
    prepared: &Prepared,
    evidence: &LeanEvidence,
    audit: Option<&audit::Audit<'_>>,
    memo: &CertificateSession,
    replays: &module_cache::ReplaySession,
) -> Report {
    let Prepared {
        program: elaborated,
        diagnostics,
        inline_audit,
        plan,
        entry_files,
        seeds,
        ..
    } = prepared;
    let owned_audit = inline_audit.as_ref().map(|(theory, scope)| audit::Audit {
        theory,
        scope,
        witness: None,
        fixed: None,
        mode: AuditMode::Search,
    });
    let audit = audit.or(owned_audit.as_ref());
    let mut factors = BTreeMap::new();
    let memo = ComparisonMemo::new(memo);
    let mut routed = audit::Routed::new();
    let mut findings = evaluate_obligations(
        elaborated,
        evidence,
        plan,
        &memo,
        &mut factors,
        &mut routed,
        seeds,
        None,
    );
    let joint_excluded = audit.map_or_else(Vec::new, |audit| {
        audit.finish(elaborated, &mut findings, &routed, &memo, &factors)
    });
    let audit_summary = audit.filter(|a| a.mode == AuditMode::Search).map(|a| {
        audit_summary::summarize(
            a,
            elaborated,
            &prepared.fixed,
            &findings,
            &routed,
            &memo,
            evidence,
            seeds,
            replays,
            !joint_excluded.is_empty(),
        )
    });
    let resolved = &elaborated.resolved;
    let synthetic: BTreeSet<_> = audit
        .into_iter()
        .flat_map(|audit| resolved.scope_closure(audit.scope))
        .flat_map(|name| {
            let scope = &resolved.scopes[name];
            [
                scope.block_id("global_joint"),
                scope.block_id("q_dmap"),
                scope.block_id("shared_witness"),
            ]
        })
        .collect();
    let retained = |id: &String| resolved.entry_obligations.contains(id) || synthetic.contains(id);
    let open_goals = goals::open_goals(
        elaborated,
        &findings,
        findings.keys().filter(|id| retained(id)),
        &routed,
        audit.map(|a| a.scope),
    );
    findings.retain(|id, _| retained(id));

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
    let mut coverage = CoverageMatrix::from_findings(&ordered_findings);
    coverage.joint_excluded = joint_excluded;
    coverage.incomplete = audit.map(|_| {
        ordered_findings
            .iter()
            .filter(|f| {
                !synthetic.contains(&f.obligation_id)
                    && matches!(
                        f.disposition,
                        Disposition::Blocked { .. } | Disposition::Unassessed { .. }
                    )
            })
            .count()
    });

    Report {
        artifact_provenance: elaborated.artifact_provenance.clone(),
        backend_point: None,
        audit_summary,
        axiom_summary: plumb_evaluate::ledger::axiom_report(
            findings.values().map(|f| &f.assumptions),
            None,
        )
        .summary(),
        open_goals,
        scope_id: audit.map(|a| a.scope.to_owned()),
        scope_notes: elaborated
            .resolved
            .active_scopes()
            .filter(|scope| audit.is_some() || entry_files.contains(&scope.span.file))
            .filter_map(|scope| {
                let notes: Vec<_> = scope
                    .entries
                    .iter()
                    .filter_map(|entry| {
                        let plumb_syntax::ast::ScopeEntry::Note { name, text } = &entry.node else {
                            return None;
                        };
                        Some(ScopeNote {
                            name: name.as_ref().map(plumb_syntax::ast::Path::dotted),
                            text: text.value.clone(),
                        })
                    })
                    .collect();
                (!notes.is_empty()).then(|| (scope.name.clone(), notes))
            })
            .collect(),
        diagnostics: diagnostics.clone(),
        emitted: factors
            .into_iter()
            .map(|(id, f)| (id, Arc::unwrap_or_clone(f)))
            .collect(),
        findings,
        expectations,
        coverage,
        ir_sha256: elaborated.ir_sha256.clone(),
    }
}

fn upstream_state(disposition: &Disposition) -> Option<&'static str> {
    match disposition {
        Disposition::Evaluated {
            outcome: Outcome::Compared { .. } | Outcome::ConditionalResult { .. },
        } => None,
        Disposition::Evaluated {
            outcome: Outcome::Conflict { .. },
        } => Some("conflicts with its evidence"),
        Disposition::Evaluated {
            outcome: Outcome::NonIdentifiable { .. },
        } => Some("is not identifiable"),
        Disposition::Evaluated {
            outcome: Outcome::SystematicsLimited { .. },
        } => Some("is limited by its systematics"),
        Disposition::Evaluated {
            outcome: Outcome::Unresolved { .. },
        } => Some("is unresolved"),
        Disposition::Blocked { .. } => Some("is blocked"),
        Disposition::Unassessed { .. } => Some("is unassessed"),
        Disposition::OutOfScope { .. } => Some("is out of scope"),
    }
}

fn referee_math_premise<'a>(
    p: &'a plumb_syntax::ir::ResolvedProgram,
    id: &str,
) -> Option<&'a plumb_syntax::ir::ResolvedAssumption> {
    let a = p.assumptions.get(id)?;
    let claim = p.claims.get(&a.discharging_claim()?.dotted())?;
    (a.kind.dischargeable()
        && !p.candidate_files.contains(&a.span.file)
        && !p.candidate_files.contains(&claim.span.file))
    .then_some(a)
}

/// Evaluates a comparison, crediting library mathematical premises whose discharging claims passed.
pub(crate) fn evaluate_with_discharged_premises(
    elaborated: &ElaboratedProgram,
    compare: &plumb_syntax::ir::ResolvedCompare,
    findings: &BTreeMap<String, Finding>,
    memo: &ComparisonMemo,
    factors: &plumb_evaluate::compare::Factors,
) -> Finding {
    let proved = discharged_premises(elaborated, findings, || {
        plumb_evaluate::ledger::collect_compare_ledger(elaborated, compare)
    });
    evaluate_compare_with_memo(elaborated, compare, memo, factors, Some(findings), &proved)
}

/// Adds the library mathematical premises whose discharging claims passed as conditioning premises.
pub(crate) fn with_discharged_premises<'a>(
    elaborated: &ElaboratedProgram,
    compare: &'a plumb_syntax::ir::ResolvedCompare,
    findings: &BTreeMap<String, Finding>,
) -> std::borrow::Cow<'a, plumb_syntax::ir::ResolvedCompare> {
    let proved = discharged_premises(elaborated, findings, || {
        plumb_evaluate::ledger::collect_compare_ledger(elaborated, compare)
    });
    if proved.is_empty() {
        return std::borrow::Cow::Borrowed(compare);
    }
    let mut compare = compare.clone();
    compare
        .judges
        .push(proof_grants(&elaborated.resolved, &proved, compare.span));
    std::borrow::Cow::Owned(compare)
}

fn proof_grants(
    p: &ResolvedProgram,
    proved: &[String],
    span: plumb_syntax::span::Span,
) -> Spanned<plumb_syntax::ast::Judge> {
    Spanned {
        node: plumb_syntax::ast::Judge::Assuming(
            proved
                .iter()
                .map(|id| plumb_syntax::ast::Path::named(id, p.assumptions[id].name_span))
                .collect(),
        ),
        span,
    }
}

fn evaluate_fit_with_discharged_premises(
    elaborated: &ElaboratedProgram,
    fit: &plumb_syntax::ir::ResolvedFit,
    findings: &BTreeMap<String, Finding>,
    memo: &ComparisonMemo,
    factors: &mut plumb_evaluate::compare::Factors,
) -> Finding {
    let proved = discharged_premises(elaborated, findings, || {
        own_obligation_ledger(elaborated, &fit.decl.name.text)
    });
    let mut fit = std::borrow::Cow::Borrowed(fit);
    if !proved.is_empty() {
        let grant = proof_grants(&elaborated.resolved, &proved, fit.span);
        fit.to_mut().decl.judges.push(grant);
    }
    plumb_evaluate::compare::evaluate_fit(elaborated, &fit, memo.certificates, factors)
}

/// Library mathematical premises of an obligation whose discharging claims passed.
fn discharged_premises(
    elaborated: &ElaboratedProgram,
    findings: &BTreeMap<String, Finding>,
    ledger: impl FnOnce() -> AssumptionLedger,
) -> Vec<String> {
    let p = &elaborated.resolved;
    if p.audit_scope.is_some()
        && p.assumptions
            .values()
            .any(|a| a.discharging_claim().is_some())
    {
        ledger()
            .assumptions
            .keys()
            .filter_map(|id| {
                let premise = referee_math_premise(p, id)?;
                let supplier = premise.discharging_claim()?.dotted();
                upstream_state(&findings.get(&supplier)?.disposition)
                    .is_none()
                    .then(|| id.clone())
            })
            .collect()
    } else {
        Vec::new()
    }
}

fn upstream_evidence<'a>(
    program: &ElaboratedProgram,
    name: &str,
    compare: Option<&plumb_syntax::ir::ResolvedCompare>,
    factors: &plumb_evaluate::compare::Factors,
    deps: impl IntoIterator<Item = &'a String>,
    findings: &BTreeMap<String, Finding>,
) -> (AssumptionLedger, Option<(String, &'static str)>) {
    let mut blocker: Option<(String, &'static str)> = None;
    let projections = std::cell::LazyCell::new(|| {
        plumb_evaluate::ledger::projected_fits(program, name, compare, factors)
    });
    let upstream = deps.into_iter().filter_map(|dep| {
        let previous = findings.get(dep);
        let state = match previous {
            // Only a certified projection can be used independently of a
            // refused sibling. A read of the complete fit still blocks.
            Some(prev)
                if matches!(
                    prev.disposition,
                    Disposition::Blocked {
                        reason: RefusalReason::UnspecifiedUncertainty,
                        ..
                    }
                ) && projections.contains_key(dep) =>
            {
                None
            }
            Some(prev) => upstream_state(&prev.disposition),
            None => Some("has not been evaluated"),
        };
        if blocker.is_none()
            && let Some(state) = state
        {
            blocker = Some((dep.clone(), state));
        }
        previous
    });
    let ledger =
        plumb_evaluate::ledger::inherited_ledger(program, name, compare, factors, upstream);
    (ledger, blocker)
}

fn blocked_upstream(
    name: &str,
    ledger: AssumptionLedger,
    (blocked_by, state): (String, &'static str),
) -> Finding {
    Finding {
        obligation_id: name.to_owned(),
        observed: Vec::new(),
        comparison_inputs: None,
        execution: ExecutionState::NotRun,
        premise_admissibility: PremiseAdmissibility::Unchecked,
        disposition: Disposition::Blocked {
            reason: RefusalReason::BlockedByUpstream,
            blocked_by: Some(blocked_by.clone()),
            detail: format!("Upstream obligation `{blocked_by}` {state}."),
        },
        assumptions: ledger,
        active_biases: Vec::new(),
        checker_id: None,
        bridge_id: None,
        measures: BTreeMap::new(),
        assumption_hitting_sets: None,
    }
}

/// Evaluates entry obligations and their transitive dependencies, including imported obligations.
///
/// A seed stands in only for the kernel result of a claim or fit. Whether the obligation runs at
/// all, and the upstream assumptions and discharges its ledger records, always come from this
/// program's own dependencies. `capture` receives each claim's and fit's kernel result, with the
/// factors it emits, before that merge.
#[doc(hidden)]
#[allow(clippy::too_many_arguments)]
pub fn evaluate_obligations(
    elaborated: &ElaboratedProgram,
    evidence: &LeanEvidence,
    (order, deps): &ObligationPlan,
    memo: &ComparisonMemo,
    factors: &mut plumb_evaluate::compare::Factors,
    routed: &mut audit::Routed,
    seeds: &module_cache::Seeds,
    mut capture: Option<&mut module_cache::Captured>,
) -> BTreeMap<String, Finding> {
    let mut findings: BTreeMap<String, Finding> = BTreeMap::new();

    for name in order {
        let (upstream_ledger, blocker) = upstream_evidence(
            elaborated,
            name,
            None,
            factors,
            deps.get(name).into_iter().flatten(),
            &findings,
        );
        if let Some(blocker) = blocker {
            let mut ledger = own_obligation_ledger(elaborated, name);
            ledger.extend_from(&upstream_ledger);
            record_discharges(elaborated, &findings, &mut ledger);
            findings.insert(name.clone(), blocked_upstream(name, ledger, blocker));
            continue;
        }

        let mut finding = if let Some(seeded) = seeds.findings.get(name) {
            for (id, factor) in seeds.factors.iter().filter(|(_, f)| f.fit == *name) {
                factors.insert(id.clone(), Arc::clone(factor));
            }
            seeded.clone()
        } else if let Some(claim) = elaborated.resolved.claims.get(name) {
            if claim.method.name.text == "lean" {
                evaluate_lean_claim(elaborated, claim, evidence)
            } else {
                evaluate_claim(elaborated, claim)
            }
        } else if let Some(fit) = elaborated.resolved.fits.get(name) {
            evaluate_fit_with_discharged_premises(elaborated, fit, &findings, memo, factors)
        } else if let Some(compare) = elaborated.resolved.compares.get(name) {
            audit::evaluate_block(elaborated, compare, &findings, memo, factors, routed)
        } else {
            let mut measures = BTreeMap::new();
            if let Some(open) = elaborated.resolved.open_obligations.get(name)
                && !open.phenomenon.is_empty()
            {
                measures.insert("phenomenon".to_string(), open.phenomenon.clone().into());
            }
            Finding {
                obligation_id: name.clone(),
                observed: Vec::new(),
                comparison_inputs: None,
                execution: ExecutionState::NotRun,
                premise_admissibility: PremiseAdmissibility::Unchecked,
                disposition: Disposition::Unassessed {
                    reason: UnassessedReason::OpenObligation,
                },
                assumptions: AssumptionLedger::default(),
                active_biases: Vec::new(),
                checker_id: None,
                bridge_id: None,
                measures,
                assumption_hitting_sets: None,
            }
        };
        if let Some(capture) = capture.as_deref_mut()
            && (elaborated.resolved.claims.contains_key(name)
                || elaborated.resolved.fits.contains_key(name))
        {
            capture.record(name, &finding, factors);
        }
        finding.assumptions.extend_from(&upstream_ledger);
        record_discharges(elaborated, &findings, &mut finding.assumptions);
        if let Some(fit) = elaborated.resolved.fits.get(name) {
            record_fit_evidence(elaborated, &fit.decl, &findings, &upstream_ledger, factors);
        }
        findings.insert(name.clone(), finding);
    }

    findings
}

fn record_fit_evidence(
    program: &ElaboratedProgram,
    fit: &plumb_syntax::ast::FitDecl,
    findings: &BTreeMap<String, Finding>,
    upstream: &AssumptionLedger,
    factors: &mut plumb_evaluate::compare::Factors,
) {
    let name = &fit.name.text;
    let mut selected = BTreeMap::new();
    // A proof of one emission's premise may itself carry assumptions.
    if !upstream.assumptions.is_empty() && fit.emissions().nth(1).is_some() {
        let after = scope_predecessors(&program.resolved);
        for (key, factor) in factors.iter() {
            if factor.fit == *name && key != name {
                let deps = predecessors(program, key, after.get(name));
                let ledger = plumb_evaluate::ledger::inherited_ledger(
                    program,
                    key,
                    None,
                    factors,
                    deps.iter().filter_map(|dep| findings.get(dep)),
                );
                selected.insert(key.clone(), ledger);
            }
        }
    }
    for (key, factor) in factors.iter_mut().filter(|(_, f)| f.fit == *name) {
        let ledger = &mut Arc::make_mut(factor).assumptions;
        ledger.extend_from(selected.get(key).unwrap_or(upstream));
        record_discharges(program, findings, ledger);
    }
}

/// Marks each premise of `ledger` whose discharging claim passed with the proof that discharged it.
fn record_discharges(
    elaborated: &ElaboratedProgram,
    findings: &BTreeMap<String, Finding>,
    ledger: &mut AssumptionLedger,
) {
    for a in ledger.assumptions.values_mut() {
        if let Some(d) = elaborated
            .resolved
            .assumptions
            .get(&a.id)
            .and_then(|a| a.discharging_claim())
            && let Some(f) = findings.get(&d.dotted())
            && upstream_state(&f.disposition).is_none()
            && let Some(checker) = &f.checker_id
        {
            let theorem = match &f.premise_admissibility {
                PremiseAdmissibility::Witnessed { witness }
                    if f.checker_id.as_deref() == Some("lean") =>
                {
                    Some(witness.clone())
                }
                _ => None,
            };
            let axioms = f
                .measures
                .get("axioms")
                .and_then(plumb_domain::Measure::as_str)
                .into_iter()
                .flat_map(|s| s.split(", "))
                .filter(|s| !s.is_empty())
                .map(str::to_owned)
                .collect();
            a.discharged_by = Some(plumb_domain::DischargedBy {
                claim: d.dotted(),
                checker: checker.clone(),
                theorem,
                axioms,
            });
        }
    }
}

fn scope_predecessors(p: &plumb_syntax::ir::ResolvedProgram) -> BTreeMap<String, Vec<String>> {
    let mut after: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for scope in p.active_scopes() {
        for (name, deps) in scope.dependencies() {
            let list = after.entry(name).or_default();
            for dep in deps {
                if !list.contains(&dep.dotted()) {
                    list.push(dep.dotted());
                }
            }
        }
    }
    after
}

#[doc(hidden)]
pub fn obligation_plan(
    elaborated: &ElaboratedProgram,
) -> (Vec<String>, BTreeMap<String, Vec<String>>) {
    plan_for(elaborated, &elaborated.resolved.entry_obligations)
}

// A projected fit need not be named by a scope entry. Its single result must have
// authority in every scope that consumes it, including through other fits' pins.
fn assign_fit_scopes(p: &mut ResolvedProgram, (order, deps): &ObligationPlan) {
    if p.audit_scope.is_none() || p.fits.is_empty() || p.active_scopes().nth(1).is_none() {
        return;
    }
    let mut users = BTreeMap::<String, BTreeSet<String>>::new();
    for scope in p.active_scopes() {
        for (id, _) in scope.dependencies() {
            users.entry(id).or_default().insert(scope.name.clone());
        }
    }
    for id in order.iter().rev() {
        let Some(scopes) = users.remove(id) else {
            continue;
        };
        for dep in &deps[id] {
            users
                .entry(dep.clone())
                .or_default()
                .extend(scopes.iter().cloned());
        }
        if p.fits.contains_key(id) {
            p.audit_obligation_scopes.insert(id.clone(), scopes);
        }
    }
}

fn predecessors(
    elaborated: &ElaboratedProgram,
    name: &str,
    after: Option<&Vec<String>>,
) -> Vec<String> {
    let mut list = after.cloned().unwrap_or_default();
    for dep in derived_upstreams(elaborated, name)
        .into_iter()
        .chain(discharge_suppliers(elaborated, name))
    {
        if !list.contains(&dep) {
            list.push(dep);
        }
    }
    list
}

fn plan_for(
    elaborated: &ElaboratedProgram,
    entry_names: &BTreeSet<String>,
) -> (Vec<String>, BTreeMap<String, Vec<String>>) {
    let after = scope_predecessors(&elaborated.resolved);
    let mut deps: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut optional = audit::route_predecessors(elaborated);
    let mut schedule = BTreeMap::new();
    let mut needed: BTreeSet<String> = BTreeSet::new();
    let mut todo: Vec<String> = entry_names.iter().rev().cloned().collect();
    while let Some(name) = todo.pop() {
        if !needed.insert(name.clone()) {
            continue;
        }
        let list = predecessors(elaborated, &name, after.get(&name));
        let mut predecessors = list.clone();
        predecessors.extend(optional.remove(&name).into_iter().flatten());
        predecessors.sort();
        predecessors.dedup();
        todo.extend(
            predecessors
                .iter()
                .filter(|d| !needed.contains(*d))
                .cloned(),
        );
        schedule.insert(name.clone(), predecessors);
        deps.insert(name, list);
    }

    let order = topo_order(&needed, &schedule);
    (order, deps)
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
    for node in nodes {
        if !order.contains(node) {
            order.push(node.clone());
        }
    }
    order
}

#[doc(hidden)]
pub fn has_errors(diagnostics: &[Diagnostic]) -> bool {
    diagnostics
        .iter()
        .any(|diag| diag.severity == Severity::Error)
}

pub fn empty_report(diagnostics: Vec<Diagnostic>) -> Report {
    Report {
        artifact_provenance: BTreeMap::new(),
        backend_point: None,
        audit_summary: None,
        axiom_summary: Default::default(),
        open_goals: Vec::new(),
        scope_id: None,
        scope_notes: BTreeMap::new(),
        diagnostics,
        findings: BTreeMap::new(),
        expectations: BTreeMap::new(),
        emitted: BTreeMap::new(),
        coverage: CoverageMatrix::default(),
        ir_sha256: String::new(),
    }
}
