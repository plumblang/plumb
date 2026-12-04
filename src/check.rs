use self::audit::AuditMode;
use crate::evaluate::ledger::{discharge_suppliers, own_obligation_ledger};
pub(crate) mod audit;
mod audit_summary;

use crate::domain::{
    AssumptionLedger, AuditBody, CoverageMatrix, Disposition, ExecutionState, Finding, Outcome,
    PremiseAdmissibility, RefusalReason, ScopeId, ScopeNote, UnassessedReason,
};
use crate::evaluate::claims::evaluate_claim;
use crate::evaluate::compare::{ComparisonMemo, evaluate_compare_with_memo};
use crate::evaluate::graph::{check_cycles, derived_upstreams};
use crate::evaluate::lean::{LeanEvidence, evaluate_lean_claim};
use crate::evaluate::linalg::CertificateSession;
use crate::evaluate::roles::{
    compare_carries_ontology, effective_theory_grants, standalone_bridge_grants,
};
use crate::stdlib::std_modules;
use crate::syntax::ast::{ItemKind, Member, Module};
use crate::syntax::diag::{Code, Diagnostic, Severity};
use crate::syntax::elab::{
    DefDimensions, check_epistemics, recheck_parity_compares, sort_diagnostics,
};
use crate::syntax::ir::{ElaboratedProgram, ResolvedProgram, expectation_matches, symbol_id};
use crate::syntax::parser::{Parse, parse};
use crate::syntax::resolve::{WitnessScope, resolve_program};
use crate::syntax::span::FileId;
use crate::syntax::span::{SourceFile, Spanned};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

pub trait ArtifactStore {
    fn bytes(&self, sha256: &str) -> Option<&[u8]>;
    fn sha256_for_path(&self, _path: &str) -> Option<&str> {
        None
    }
}

#[derive(Debug, Clone, Default)]
pub struct MemoryStore {
    blobs: BTreeMap<String, Arc<[u8]>>,
    paths: BTreeMap<String, String>,
}

impl MemoryStore {
    pub fn insert(&mut self, sha256: impl Into<String>, bytes: impl Into<Arc<[u8]>>) {
        self.blobs.insert(sha256.into(), bytes.into());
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
        self.blobs.insert(sha, bytes.into());
    }

    pub fn remove_path(&mut self, path: &str) -> Option<String> {
        self.paths.remove(path)
    }

    pub fn remove_bytes(&mut self, sha256: &str) -> Option<Vec<u8>> {
        self.blobs.remove(sha256).map(|bytes| bytes.to_vec())
    }

    pub(crate) fn shared_bytes(&self, sha256: &str) -> Option<&Arc<[u8]>> {
        self.blobs.get(sha256)
    }

    pub(crate) fn extend_from(&mut self, other: &MemoryStore) {
        self.paths
            .extend(other.paths.iter().map(|(k, v)| (k.clone(), v.clone())));
        self.blobs
            .extend(other.blobs.iter().map(|(k, v)| (k.clone(), Arc::clone(v))));
    }

    pub fn path_pins(&self) -> &BTreeMap<String, String> {
        &self.paths
    }
}

impl ArtifactStore for MemoryStore {
    fn bytes(&self, sha256: &str) -> Option<&[u8]> {
        self.blobs.get(sha256).map(|bytes| &**bytes)
    }

    fn sha256_for_path(&self, path: &str) -> Option<&str> {
        self.paths.get(path).map(String::as_str)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Report {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub backend_point: Option<crate::domain::verdict::BackendPoint>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub audit_summary: Option<crate::domain::AuditSummary>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub scope_id: Option<ScopeId>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub scope_notes: BTreeMap<ScopeId, Vec<ScopeNote>>,
    pub diagnostics: Vec<Diagnostic>,
    pub findings: BTreeMap<String, Finding>,
    pub expectations: BTreeMap<String, bool>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub emitted: BTreeMap<String, crate::domain::Factor>,
    pub coverage: CoverageMatrix,
    pub ir_sha256: String,
}

impl Report {
    pub fn to_audit_body(&self, scope_id: Option<ScopeId>) -> AuditBody {
        AuditBody {
            backend_point: self.backend_point.clone(),
            audit_summary: self.audit_summary.clone(),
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
    memo: &dyn crate::evaluate::linalg::CertificateMemo,
    version: &str,
) -> (Report, Vec<crate::evaluate::linalg::SpdCertificate>) {
    let session = CertificateSession::new(memo, version);
    let report = match prepare(sources, library, store, None) {
        Ok(prepared) => check_with_memo(&prepared, &LeanEvidence::new(), None, &session),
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
pub(crate) struct ParseCache(BTreeMap<(FileId, [u8; 32]), Arc<Parse>>);

impl ParseCache {
    pub(crate) fn get(&mut self, file: &SourceFile) -> Arc<Parse> {
        if let Some(idx) = file.id.0.checked_sub(crate::stdlib::STD_FILE_ID_BASE)
            && let Some(&(_, _, embedded_text)) = crate::stdlib::EMBEDDED_STD.get(idx as usize)
            && file.text == embedded_text
        {
            static STD_PARSES: std::sync::OnceLock<Vec<std::sync::OnceLock<Arc<Parse>>>> =
                std::sync::OnceLock::new();
            let slots = STD_PARSES.get_or_init(|| {
                (0..crate::stdlib::EMBEDDED_STD.len())
                    .map(|_| std::sync::OnceLock::new())
                    .collect()
            });
            return Arc::clone(slots[idx as usize].get_or_init(|| Arc::new(parse(file))));
        }
        use sha2::{Digest, Sha256};
        let digest: [u8; 32] = Sha256::digest(file.text.as_bytes()).into();
        let key = (file.id, digest);
        if let Some(parsed) = self.0.get(&key) {
            return Arc::clone(parsed);
        }
        let parsed = Arc::new(parse(file));
        self.0.insert(key, Arc::clone(&parsed));
        parsed
    }

    pub(crate) fn extend_from(&mut self, other: &ParseCache) {
        self.0.extend(
            other
                .0
                .iter()
                .map(|(&key, parsed)| (key, Arc::clone(parsed))),
        );
    }
}

type ObligationPlan = (Vec<String>, BTreeMap<String, Vec<String>>);
pub(crate) struct Prepared {
    pub program: ElaboratedProgram,
    plan: ObligationPlan,
    entry_files: BTreeSet<FileId>,
    def_dims: DefDimensions,
    diagnostics: Vec<Diagnostic>,
    inline_audit: Option<(String, String)>,
}

impl Prepared {
    fn set_parity_point(
        &mut self,
        names: &WitnessScope,
        audit: &audit::Audit<'_>,
    ) -> Result<(), Vec<Diagnostic>> {
        debug_assert!(audit.mode == AuditMode::Parity);
        let mut witness = BTreeMap::new();
        let diagnostics = audit.parse_witness(&mut witness);
        if has_errors(&diagnostics) {
            return Err(diagnostics);
        }
        let diagnostics = names.resolve(&mut witness);
        if has_errors(&diagnostics) {
            return Err(diagnostics);
        }
        let program = &mut self.program;
        let diagnostics = audit.instantiate(&mut program.resolved, &witness, &BTreeMap::new());
        if has_errors(&diagnostics) {
            return Err(diagnostics);
        }
        let diagnostics = check_cycles(&program.resolved);
        if has_errors(&diagnostics) {
            return Err(diagnostics);
        }
        let mut diagnostics = self.diagnostics.clone();
        recheck_parity_compares(program, audit.scope, &mut self.def_dims, &mut diagnostics);
        if has_errors(&diagnostics) {
            return Err(diagnostics);
        }
        check_witness_values_and_bounds(program, Some(audit), &witness, &BTreeMap::new())?;
        self.plan = obligation_plan(program);
        Ok(())
    }

    pub(crate) fn obligation_order(&self) -> &[String] {
        &self.plan.0
    }
}

pub(crate) struct ParitySession<'a> {
    theory: &'a str,
    scope: &'a str,
    names: WitnessScope,
    prepared: Option<Prepared>,
}

impl<'a> ParitySession<'a> {
    pub(crate) fn new(theory: &'a str, scope: &'a str) -> Self {
        Self {
            theory,
            scope,
            names: WitnessScope::default(),
            prepared: None,
        }
    }

    pub(crate) fn prepare_point(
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
                prepared.set_parity_point(&self.names, &audit)?;
                prepared
            }
            None => {
                parsed.prepare_with_witness_scope(store, Some(&audit), Some(&mut self.names))?
            }
        };
        Ok(self.prepared.insert(prepared))
    }
}

pub(crate) fn prepare(
    sources: &[SourceFile],
    library_sources: &BTreeMap<String, SourceFile>,
    store: &dyn ArtifactStore,
    audit: Option<&audit::Audit<'_>>,
) -> Result<Prepared, Vec<Diagnostic>> {
    ParsedProgram::read(
        sources,
        library_sources,
        audit.is_some(),
        &mut ParseCache::default(),
    )?
    .prepare(store, audit)
}

pub(crate) struct ParsedProgram {
    entry_modules: Vec<Module>,
    entry_names: BTreeSet<String>,
    library_modules: BTreeMap<String, Module>,
    all_sources: Vec<SourceFile>,
    diagnostics: Vec<Diagnostic>,
    directive: Option<(String, String)>,
}

impl ParsedProgram {
    pub(crate) fn entry_theory_members(&mut self, name: &str) -> Option<&mut [Spanned<Member>]> {
        self.entry_modules
            .iter_mut()
            .flat_map(|module| &mut module.items)
            .find_map(|item| match &mut item.kind {
                ItemKind::Theory {
                    name: id, members, ..
                } if id.text == name => Some(members.as_mut_slice()),
                _ => None,
            })
    }

    pub(crate) fn unauthorized_backend_scope(
        &self,
        scope: &str,
        provider: &str,
    ) -> Result<Option<String>, Vec<Diagnostic>> {
        use crate::syntax::ast::{ScopeEntry, ScopePolicy};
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
        let import = crate::syntax::ast::Import {
            path: crate::syntax::ast::Path::named(owner, span),
            items: Vec::new(),
            span,
        };
        let (resolved, diagnostics) = audit::resolve_referee(&self.library_modules, import);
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

    pub(crate) fn entry_name(&self) -> Option<&str> {
        self.all_sources.first().map(|s| s.name.as_str())
    }

    pub(crate) fn read(
        sources: &[SourceFile],
        library_sources: &BTreeMap<String, SourceFile>,
        external_audit: bool,
        cache: &mut ParseCache,
    ) -> Result<Self, Vec<Diagnostic>> {
        let mut diagnostics = Vec::new();
        let mut has_error_item = false;
        let mut entry_modules = Vec::with_capacity(sources.len());
        let mut entry_names = BTreeSet::new();
        let mut all_sources: Vec<SourceFile> = sources.to_vec();

        for source in sources {
            if let Some(mod_name) = source
                .workspace_module
                .clone()
                .or_else(|| infer_std_module_name(&source.name))
            {
                entry_names.insert(mod_name);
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

        if has_error_item || has_errors(&diagnostics) {
            return Err(diagnostics);
        }

        let mut directives = entry_modules
            .iter()
            .flat_map(|m| &m.items)
            .filter_map(|item| {
                if let ItemKind::Audit { theory, scope } = &item.kind {
                    Some((theory.dotted(), scope.dotted(), item.span))
                } else {
                    None
                }
            });
        let directive = directives.next();
        if let Some((_, _, span)) = directives.next() {
            return Err(vec![Diagnostic::syntax_error(
                crate::syntax::diag::Code::DuplicateClause,
                span,
                "an audit entry selects one theory and frozen scope",
                "put each audit in its own entry module",
            )]);
        }
        let audit = external_audit || directive.is_some();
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

        if has_error_item || has_errors(&diagnostics) {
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

    pub(crate) fn prepare(
        &self,
        store: &dyn ArtifactStore,
        audit: Option<&audit::Audit<'_>>,
    ) -> Result<Prepared, Vec<Diagnostic>> {
        self.prepare_with_witness_scope(store, audit, None)
    }

    pub(crate) fn prepare_with_witness_scope(
        &self,
        store: &dyn ArtifactStore,
        audit: Option<&audit::Audit<'_>>,
        witness_scope: Option<&mut WitnessScope>,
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
        let include_entry_claims = audit.is_none() && inline.is_some();
        let audit = audit.or(inline.as_ref());
        let mut candidate_files = BTreeSet::new();
        let mut witness = BTreeMap::new();
        let mut fixed = BTreeMap::new();
        if let Some(audit) = audit {
            diagnostics.extend(audit.prepare(
                &mut entry_modules,
                library_modules,
                &mut candidate_files,
                &mut witness,
                &mut fixed,
            ));
            if has_errors(&diagnostics) {
                return Err(diagnostics);
            }
        }
        let witness_keys: BTreeSet<String> = witness.keys().cloned().collect();
        let mut external = std::mem::take(&mut witness);
        external.extend(std::mem::take(&mut fixed));
        let (mut resolved, mut resolve_diags) = crate::syntax::resolve::resolve_with_witness(
            &entry_modules,
            library_modules,
            entry_names,
            &mut external,
            witness_scope,
            |module, artifact| {
                crate::syntax::elab::artifact_dependency_names(store, all_sources, module, artifact)
            },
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
        if let Some(audit) = audit {
            let claims = if include_entry_claims {
                resolved.entry_obligations.clone()
            } else {
                BTreeSet::new()
            };
            diagnostics.extend(audit.instantiate(&mut resolved, &witness, &fixed));
            resolved.entry_obligations.extend(claims);
            if has_errors(&diagnostics) {
                return Err(diagnostics);
            }
        }
        if !resolved.entry_obligations.is_empty() {
            for param in resolved.theories.values().flat_map(|theory| &theory.params) {
                if let Some(call) = &param.backend
                    && param.bounds.is_none()
                {
                    diagnostics.push(Diagnostic::syntax_error(
                        crate::syntax::diag::Code::MissingClause,
                        call.span,
                        format!(
                            "parameter `{}` requires pinned backend evidence",
                            param.name.text
                        ),
                        "run plumb audit with --class and --class-sha256",
                    ));
                }
            }
        }
        diagnostics.extend(check_cycles(&resolved));
        if has_errors(&diagnostics) {
            return Err(diagnostics);
        }

        let mut def_dims = DefDimensions::new();
        let (elaborated, mut elab_diags) =
            elaborate_with_dims(resolved, all_sources, store, &mut def_dims);
        diagnostics.extend(crate::evaluate::compare::check_emissions(&elaborated));
        diagnostics.extend(crate::evaluate::roles::check_variant_relaxations(
            &elaborated,
        ));
        diagnostics.append(&mut elab_diags);
        if diagnostics.iter().any(|d| {
            d.severity == Severity::Error
                && d.code != crate::syntax::diag::Code::InvalidDataArtifact
        }) {
            return Err(diagnostics);
        }

        check_witness(&elaborated, audit, &witness, &fixed)?;
        Ok(Prepared {
            def_dims,
            plan: obligation_plan(&elaborated),
            entry_files: entry_modules
                .iter()
                .flat_map(|module| module.items.iter().map(|item| item.span.file))
                .collect(),
            program: elaborated,
            diagnostics,
            inline_audit: directive.clone(),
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
    let (program, mut diagnostics) =
        crate::syntax::elab::elaborate_with_dims(resolved, sources, store, def_dims);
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
    witness: &BTreeMap<String, crate::syntax::ast::Expr>,
    fixed: &BTreeMap<String, crate::syntax::ast::Expr>,
) -> Result<(), Vec<Diagnostic>> {
    if elaborated
        .resolved
        .assumptions
        .values()
        .any(|a| a.discharge.is_some())
    {
        let errors = crate::evaluate::graph::discharge_cycles(elaborated);
        if !errors.is_empty() {
            return Err(errors);
        }
    }
    check_witness_values_and_bounds(elaborated, audit, witness, fixed)
}

fn check_witness_values_and_bounds(
    elaborated: &ElaboratedProgram,
    audit: Option<&audit::Audit<'_>>,
    witness: &BTreeMap<String, crate::syntax::ast::Expr>,
    fixed: &BTreeMap<String, crate::syntax::ast::Expr>,
) -> Result<(), Vec<Diagnostic>> {
    if let Err(diag) = crate::evaluate::consistency::check_witness_values(elaborated, witness) {
        return Err(vec![*diag]);
    }
    if let Err(diag) = crate::evaluate::consistency::check_witness_values(elaborated, fixed) {
        return Err(vec![*diag]);
    }
    if let Some(audit) = audit {
        if !fixed.is_empty()
            && let Err(diag) = crate::evaluate::consistency::check_fixed_point_bounds(
                elaborated,
                audit.theory,
                fixed,
            )
        {
            return Err(vec![*diag]);
        }
        if audit.mode == AuditMode::Parity
            && let Err(diag) = crate::evaluate::consistency::check_fixed_point_bounds(
                elaborated,
                audit.theory,
                witness,
            )
        {
            return Err(vec![*diag]);
        }
    }
    Ok(())
}

pub(crate) fn check_with_lean_evidence(
    prepared: &Prepared,
    evidence: &LeanEvidence,
    audit: Option<&audit::Audit<'_>>,
) -> Report {
    check_with_memo(prepared, evidence, audit, &CertificateSession::default())
}
pub(crate) fn check_with_memo(
    prepared: &Prepared,
    evidence: &LeanEvidence,
    audit: Option<&audit::Audit<'_>>,
    memo: &CertificateSession,
) -> Report {
    let Prepared {
        program: elaborated,
        diagnostics,
        inline_audit,
        plan,
        entry_files,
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
    let mut findings =
        evaluate_obligations(elaborated, evidence, plan, &memo, &mut factors, &mut routed);
    let joint_excluded = audit.map_or_else(Vec::new, |audit| {
        audit.finish(elaborated, &mut findings, &routed, &memo, &factors)
    });
    let audit_summary = audit.filter(|a| a.mode == AuditMode::Search).map(|a| {
        audit_summary::summarize(
            a,
            elaborated,
            &findings,
            &routed,
            &memo,
            &factors,
            evidence,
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
    findings.retain(|id, _| resolved.entry_obligations.contains(id) || synthetic.contains(id));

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
    coverage.uncovered = audit.map(|_| {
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
        backend_point: None,
        audit_summary,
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
                        let crate::syntax::ast::ScopeEntry::Note { name, text } = &entry.node
                        else {
                            return None;
                        };
                        Some(ScopeNote {
                            name: name.as_ref().map(crate::syntax::ast::Path::dotted),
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

pub(crate) fn infer_std_module_name(path: &str) -> Option<String> {
    let norm = path.replace('\\', "/");
    let rest = norm
        .strip_prefix("std/")
        .or_else(|| norm.rsplit_once("/std/").map(|(_, r)| r))?;
    let stem = rest.strip_suffix(".plumb")?;
    if stem.is_empty() {
        return None;
    }
    Some(format!("std.{}", stem.replace('/', ".")))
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
    p: &'a crate::syntax::ir::ResolvedProgram,
    id: &str,
) -> Option<&'a crate::syntax::ir::ResolvedAssumption> {
    let a = p.assumptions.get(id)?;
    let claim = p.claims.get(&a.discharge.as_ref()?.claim.dotted())?;
    (a.kind == crate::domain::AssumptionKind::MathematicalPremise
        && !p.candidate_files.contains(&a.span.file)
        && !p.candidate_files.contains(&claim.span.file))
    .then_some(a)
}

/// Evaluates a comparison, crediting library mathematical premises whose discharging claims passed.
pub(crate) fn evaluate_with_discharged_premises(
    elaborated: &ElaboratedProgram,
    compare: &crate::syntax::ir::ResolvedCompare,
    findings: &BTreeMap<String, Finding>,
    memo: &ComparisonMemo,
    factors: &crate::evaluate::compare::Factors,
) -> Finding {
    let proved = discharged_premises(elaborated, compare, findings);
    evaluate_compare_with_memo(elaborated, compare, memo, factors, Some(findings), &proved)
}

/// Adds the library mathematical premises whose discharging claims passed as conditioning premises.
pub(crate) fn with_discharged_premises<'a>(
    elaborated: &ElaboratedProgram,
    compare: &'a crate::syntax::ir::ResolvedCompare,
    findings: &BTreeMap<String, Finding>,
) -> std::borrow::Cow<'a, crate::syntax::ir::ResolvedCompare> {
    let proved = discharged_premises(elaborated, compare, findings);
    if proved.is_empty() {
        return std::borrow::Cow::Borrowed(compare);
    }
    let p = &elaborated.resolved;
    let mut compare = compare.clone();
    compare.judges.push(crate::syntax::span::Spanned {
        node: crate::syntax::ast::Judge::Assuming(
            proved
                .iter()
                .map(|id| crate::syntax::ast::Path::named(id, p.assumptions[id].name_span))
                .collect(),
        ),
        span: compare.span,
    });
    std::borrow::Cow::Owned(compare)
}

/// Library mathematical premises of a comparison whose discharging claims passed.
fn discharged_premises(
    elaborated: &ElaboratedProgram,
    compare: &crate::syntax::ir::ResolvedCompare,
    findings: &BTreeMap<String, Finding>,
) -> Vec<String> {
    let p = &elaborated.resolved;
    if p.audit_scope.is_some() && p.assumptions.values().any(|a| a.discharge.is_some()) {
        crate::evaluate::ledger::collect_compare_ledger(elaborated, compare)
            .assumptions
            .keys()
            .filter_map(|id| {
                let premise = referee_math_premise(p, id)?;
                let supplier = premise.discharge.as_ref()?.claim.dotted();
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
    deps: impl IntoIterator<Item = &'a String>,
    findings: &BTreeMap<String, Finding>,
) -> (AssumptionLedger, Option<(String, &'static str)>) {
    let mut upstream_ledger = AssumptionLedger::default();
    let mut blocker: Option<(String, &'static str)> = None;
    for dep in deps {
        let state = match findings.get(dep) {
            Some(prev) => {
                upstream_ledger.extend_from(&prev.assumptions);
                upstream_state(&prev.disposition)
            }
            None => Some("has not been evaluated"),
        };
        if blocker.is_none()
            && let Some(state) = state
        {
            blocker = Some((dep.clone(), state));
        }
    }
    (upstream_ledger, blocker)
}

fn blocked_upstream(
    name: &str,
    ledger: AssumptionLedger,
    (blocked_by, state): (String, &'static str),
) -> Finding {
    Finding {
        obligation_id: name.to_owned(),
        observed: Vec::new(),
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
fn evaluate_obligations(
    elaborated: &ElaboratedProgram,
    evidence: &LeanEvidence,
    (order, deps): &ObligationPlan,
    memo: &ComparisonMemo,
    factors: &mut crate::evaluate::compare::Factors,
    routed: &mut audit::Routed,
) -> BTreeMap<String, Finding> {
    let mut findings: BTreeMap<String, Finding> = BTreeMap::new();

    for name in order {
        let (upstream_ledger, blocker) =
            upstream_evidence(deps.get(name).into_iter().flatten(), &findings);
        if let Some(blocker) = blocker {
            let mut ledger = own_obligation_ledger(elaborated, name);
            ledger.extend_from(&upstream_ledger);
            findings.insert(name.clone(), blocked_upstream(name, ledger, blocker));
            continue;
        }

        let mut finding = if let Some(claim) = elaborated.resolved.claims.get(name) {
            if claim.method.name.text == "lean" {
                evaluate_lean_claim(elaborated, claim, evidence)
            } else {
                evaluate_claim(elaborated, claim)
            }
        } else if let Some(fit) = elaborated.resolved.fits.get(name) {
            crate::evaluate::compare::evaluate_fit(elaborated, fit, memo.certificates, factors)
        } else if let Some(compare) = elaborated.resolved.compares.get(name) {
            audit::evaluate_block(elaborated, compare, &findings, memo, factors, routed)
        } else {
            let mut measures = BTreeMap::new();
            if let Some(open) = elaborated.resolved.open_obligations.get(name)
                && !open.phenomenon.is_empty()
            {
                measures.insert("phenomenon".to_string(), open.phenomenon.clone());
            }
            Finding {
                obligation_id: name.clone(),
                observed: Vec::new(),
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
        finding.assumptions.extend_from(&upstream_ledger);
        for a in finding.assumptions.assumptions.values_mut() {
            if let Some(d) = elaborated
                .resolved
                .assumptions
                .get(&a.id)
                .and_then(|a| a.discharge.as_ref())
                && let Some(f) = findings.get(&d.claim.dotted())
                && upstream_state(&f.disposition).is_none()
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
                    .into_iter()
                    .flat_map(|s| s.split(", "))
                    .filter(|s| !s.is_empty())
                    .map(str::to_owned)
                    .collect();
                a.discharged_by = Some(crate::domain::assumption::DischargedBy {
                    claim: d.claim.dotted(),
                    theorem,
                    axioms,
                });
            }
        }
        if elaborated.resolved.fits.contains_key(name) {
            for factor in factors.values_mut().filter(|f| f.fit == *name) {
                Arc::make_mut(factor).assumptions = finding.assumptions.clone();
            }
        }
        findings.insert(name.clone(), finding);
    }

    findings
}

fn scope_predecessors(p: &crate::syntax::ir::ResolvedProgram) -> BTreeMap<String, Vec<String>> {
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

pub(crate) fn obligation_plan(
    elaborated: &ElaboratedProgram,
) -> (Vec<String>, BTreeMap<String, Vec<String>>) {
    let after = scope_predecessors(&elaborated.resolved);
    let entry_names = &elaborated.resolved.entry_obligations;
    let mut deps: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut optional = audit::route_predecessors(elaborated);
    let mut schedule = BTreeMap::new();
    let mut needed: BTreeSet<String> = BTreeSet::new();
    let mut todo: Vec<String> = entry_names.iter().rev().cloned().collect();
    while let Some(name) = todo.pop() {
        if !needed.insert(name.clone()) {
            continue;
        }
        let mut list = after.get(&name).cloned().unwrap_or_default();
        for dep in derived_upstreams(elaborated, &name)
            .into_iter()
            .chain(discharge_suppliers(elaborated, &name))
        {
            if !list.contains(&dep) {
                list.push(dep);
            }
        }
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

fn has_errors(diagnostics: &[Diagnostic]) -> bool {
    diagnostics
        .iter()
        .any(|diag| diag.severity == Severity::Error)
}

pub(crate) fn empty_report(diagnostics: Vec<Diagnostic>) -> Report {
    Report {
        backend_point: None,
        audit_summary: None,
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::diag::Code;
    use crate::syntax::span::{FileId, SourceFile};

    fn run(text: &str) -> Report {
        check(
            &[SourceFile::with_id(FileId(0), "case.plumb", text)],
            &MemoryStore::default(),
        )
    }

    fn blocked_by(report: &Report, name: &str) -> (RefusalReason, Option<String>) {
        match &report.findings[name].disposition {
            Disposition::Blocked {
                reason, blocked_by, ..
            } => (*reason, blocked_by.clone()),
            other => panic!("`{name}` is not blocked: {other:?}"),
        }
    }

    const LINEAGE: &str = "import std.statistics

assumption stat.g          : StatisticalModel
assumption calib.anchor    : CalibrationAndInstrument
assumption ontology.unseen : PhysicalOntology

role demo.a : Dimensionless
measurement anchor : demo.a as Dimensionless {
  value 1
  noise gaussian(sigma = 1) assuming stat.g
  assuming calib.anchor
}

theory level {
  theta : Dimensionless
  predict demo.a = theta
  predict demo.b = theta
}

compare upstream_check : anchor ~ level.demo.a
  at     theta = 1
  accept chi2 <= 4
  by gaussian_ldlt

role demo.b : Dimensionless
measurement downstream : demo.b as Dimensionless {
  value 2
  noise gaussian(sigma = 1) assuming stat.g
  derived from upstream_check
}

compare downstream_check : downstream ~ level.demo.b
  at     theta = 2
  accept chi2 <= 4
  by gaussian_ldlt
";

    #[test]
    fn standalone_check_parses_only_reachable_modules() {
        let library = BTreeMap::from([
            ("unused".into(), SourceFile::new("unused.plumb", "!")),
            (
                "helper".into(),
                SourceFile::new("helper.plumb", "import unused"),
            ),
        ]);
        let run = |text: &str| {
            check_with_modules(
                &[SourceFile::new("entry.plumb", text)],
                &library,
                &MemoryStore::default(),
            )
        };
        assert!(run("def x = 1").diagnostics.is_empty());
        assert!(has_errors(&run("import helper").diagnostics));
    }

    #[test]
    fn derived_from_gates_on_upstream_blocks_and_conflicts() {
        let pass = run(LINEAGE);
        assert!(pass.diagnostics.is_empty(), "{:?}", pass.diagnostics);
        for name in ["upstream_check", "downstream_check"] {
            assert_eq!(pass.findings[name].disposition.class_key(), "compared");
        }
        assert!(
            pass.findings["downstream_check"]
                .assumptions
                .contains("calib.anchor")
        );

        let conflict = run(&LINEAGE.replace("  at     theta = 1\n", "  at     theta = 5\n"));
        assert_eq!(
            conflict.findings["upstream_check"].disposition.class_key(),
            "conflict"
        );
        assert_eq!(
            blocked_by(&conflict, "downstream_check"),
            (
                RefusalReason::BlockedByUpstream,
                Some("upstream_check".to_string())
            )
        );
        assert!(
            conflict.findings["downstream_check"]
                .assumptions
                .contains("calib.anchor")
        );

        let conditioned = LINEAGE.replace(
            "role demo.a : Dimensionless\nmeasurement anchor : demo.a as Dimensionless {\n  value 1\n",
            "role demo.a : Dimensionless\ninference anchor : demo.a as Dimensionless {\n  value 1\n  conditioned on fiducial requires ontology.unseen\n",
        );
        let laundered = run(&conditioned);
        assert_eq!(laundered.diagnostics[0].code, Code::OntologyInMeasurement);
        let refused = run(&conditioned.replace("measurement downstream", "inference downstream"));
        assert_eq!(
            blocked_by(&refused, "upstream_check").0,
            RefusalReason::IncompatibleConditioning
        );
        assert_eq!(
            blocked_by(&refused, "downstream_check"),
            (
                RefusalReason::BlockedByUpstream,
                Some("upstream_check".to_string())
            )
        );
        assert!(
            refused.findings["downstream_check"]
                .assumptions
                .contains("ontology.unseen")
        );
    }

    #[test]
    fn derived_from_must_name_a_declaration_or_a_benchmark_tag() {
        let typo = LINEAGE.replace("derived from upstream_check", "derived from upstrem_check");
        let report = run(&typo);
        let [diag] = report.diagnostics.as_slice() else {
            panic!("{:?}", report.diagnostics);
        };
        assert_eq!(diag.code, Code::UnresolvedName);
        let start = typo.find("upstrem_check").unwrap() as u32;
        assert_eq!(
            (diag.primary.span.start, diag.primary.span.end),
            (start, start + "upstrem_check".len() as u32)
        );
        assert!(report.findings.is_empty());

        let bare = run(&LINEAGE.replace("derived from upstream_check", "derived from benchmark"));
        assert_eq!(bare.diagnostics[0].code, Code::UnresolvedName);

        for lineage in ["benchmark.toy_model", "anchor", "level", "level.demo.a"] {
            let ok = run(&LINEAGE.replace(
                "derived from upstream_check",
                &format!("derived from {lineage}"),
            ));
            assert!(ok.diagnostics.is_empty(), "{lineage}: {:?}", ok.diagnostics);
        }
    }

    #[test]
    fn cycles_stop_the_check_before_elaboration() {
        let report = run("def f = 1 + f\nclaim trivial : f == 1\n  by exact_rational\n");
        assert_eq!(report.diagnostics.len(), 1);
        assert_eq!(report.diagnostics[0].code, Code::DependencyCycle);
        assert!(report.findings.is_empty() && report.ir_sha256.is_empty());

        let lineage = run(&LINEAGE.replace(
            "  value 1\n  noise gaussian(sigma = 1) assuming stat.g\n  assuming calib.anchor",
            "  value 1\n  noise gaussian(sigma = 1) assuming stat.g\n  derived from downstream_check",
        ));
        assert_eq!(lineage.diagnostics[0].code, Code::DependencyCycle);
    }

    #[test]
    fn upstreams_without_a_finding_block_their_dependents() {
        let src = LINEAGE.replace("import std.statistics\n", "").replace(
            "  assuming calib.anchor",
            "  assuming calib.anchor\n  derived from downstream_check",
        );
        let file = SourceFile::with_id(FileId(0), "case.plumb", src);
        let (resolved, diags) = crate::syntax::resolve::resolve_modules(&[parse(&file).module]);
        assert!(diags.is_empty(), "{diags:?}");
        assert_eq!(check_cycles(&resolved)[0].code, Code::DependencyCycle);
        let (elaborated, diags) = crate::syntax::elab::elaborate(
            resolved,
            std::slice::from_ref(&file),
            &MemoryStore::default(),
        );
        assert!(!has_errors(&diags), "{diags:?}");
        let findings = evaluate_obligations(
            &elaborated,
            &LeanEvidence::new(),
            &obligation_plan(&elaborated),
            &ComparisonMemo::new(&CertificateSession::default()),
            &mut BTreeMap::new(),
            &mut BTreeMap::new(),
        );
        for (name, upstream) in [
            ("downstream_check", "upstream_check"),
            ("upstream_check", "downstream_check"),
        ] {
            match &findings[name].disposition {
                Disposition::Blocked {
                    reason, blocked_by, ..
                } => {
                    assert_eq!(*reason, RefusalReason::BlockedByUpstream);
                    assert_eq!(blocked_by.as_deref(), Some(upstream), "{name}");
                }
                other => panic!("`{name}` ran without its upstream: {other:?}"),
            }
        }
    }

    #[test]
    fn imported_aliases_pool_with_the_symbol_they_rename() {
        let calib = SourceFile::with_id(
            FileId(1),
            "calib.plumb",
            "assumption calib.tie : CalibrationAndInstrument\n\nnuisance zp : mag ~ gaussian(sigma = 0.3 mag)\n  assuming calib.tie\n\nbounded sys : abs(delta) <= 0.2 mag\n  assuming calib.tie\n",
        );
        let entry = SourceFile::with_id(
            FileId(0),
            "ladder.plumb",
            "import std.statistics
import calib
import calib (zp as local_zp, sys as local_sys)

assumption stat.g : StatisticalModel

role demo.m : mag
measurement obs_a : demo.m as mag {
  value 10 mag
  shared zp along ones
  shared sys along ones
  noise gaussian(sigma = 0.3 mag) assuming stat.g
}

measurement obs_b : demo.m as mag {
  value 9.5 mag
  shared local_zp along ones
  shared local_sys along ones
  noise gaussian(sigma = 0.4 mag) assuming stat.g
}

role demo.d : mag
measurement stacked : demo.d as mag {
  value obs_a - obs_b
}

theory offset {
  mu : mag
  predict demo.d = mu
}

compare stacked_check : stacked ~ offset.demo.d
  at     mu = 0.25 mag
  by bounded_gaussian

compare pair : obs_a ~ obs_b
  by bounded_gaussian
",
        );
        let mut library = std_modules();
        library.insert("calib".to_string(), calib);
        let report = check_with_modules(&[entry], &library, &MemoryStore::default());
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        for (name, chi2) in [("stacked_check", "1/4"), ("pair", "1")] {
            let finding = &report.findings[name];
            assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
            assert_eq!(finding.measures.get("chi2").map(String::as_str), Some(chi2));
            assert!(!finding.measures.contains_key("chi2.lo"));
            assert!(finding.assumptions.contains("calib.tie"));
        }
    }

    fn with_library(entry: &str, modules: &[(&str, &str)]) -> Report {
        let mut library = std_modules();
        for (i, (name, text)) in modules.iter().enumerate() {
            library.insert(
                name.to_string(),
                SourceFile::with_id(FileId(1 + i as u32), format!("{name}.plumb"), *text),
            );
        }
        check_with_modules(
            &[SourceFile::with_id(FileId(0), "entry.plumb", entry)],
            &library,
            &MemoryStore::default(),
        )
    }

    const UPSTREAM_LIB: &str = "import std.statistics

assumption stat.u   : StatisticalModel
assumption calib.up : CalibrationAndInstrument

role demo.u : Dimensionless
measurement up_obs : demo.u as Dimensionless {
  value 1
  noise gaussian(sigma = 1) assuming stat.u
  assuming calib.up
}

theory up_level {
  theta : Dimensionless
  predict demo.u = theta
}

compare up_check : up_obs ~ up_level.demo.u
  at     theta = 1
  accept chi2 <= 4
  by gaussian_ldlt
";

    const DOWNSTREAM: &str = "import std.statistics
import lib.up

assumption stat.d : StatisticalModel

role demo.d : Dimensionless
measurement down_obs : demo.d as Dimensionless {
  value 2
  noise gaussian(sigma = 1) assuming stat.d
  derived from up_check
}

theory down_level {
  phi : Dimensionless
  predict demo.d = phi
}

compare down_check : down_obs ~ down_level.demo.d
  at     phi = 2
  accept chi2 <= 4
  by gaussian_ldlt
";

    const RUNGS: &str = "import std.statistics

assumption stat.rung  : StatisticalModel
assumption calib.rung : CalibrationAndInstrument

convention zero_point : Dimensionless = 2

def calibrated(x : Dimensionless) = x + zero_point

role demo.cal : Dimensionless
measurement cal_a : demo.cal as Dimensionless {
  value calibrated(1)
  noise gaussian(sigma = 1) assuming stat.rung
  assuming calib.rung
}

measurement cal_b : demo.cal as Dimensionless {
  value 7
  noise gaussian(sigma = 1) assuming stat.rung
}
";

    const RUNG_FIT: &str = "import rungs (cal_a, demo.cal)

convention zero_point : Dimensionless = 100

theory level {
  theta : Dimensionless
  predict demo.cal = theta
}

compare agreement : cal_a ~ level.demo.cal
  at     theta = 3
  accept chi2 <= 1
  by gaussian_ldlt
";

    fn codes(report: &Report) -> Vec<Code> {
        report.diagnostics.iter().map(|d| d.code).collect()
    }

    #[test]
    fn selectively_imported_item_brings_its_module_dependencies() {
        // `cal_a` is 1 + the module's `zero_point`, whatever the entry calls `zero_point`.
        let pass = with_library(RUNG_FIT, &[("rungs", RUNGS)]);
        assert!(pass.diagnostics.is_empty(), "{:?}", pass.diagnostics);
        let fit = &pass.findings["agreement"];
        assert_eq!(fit.disposition.class_key(), "compared");
        assert_eq!(fit.measures["chi2"], "0");
        for assumption in ["stat.rung", "calib.rung"] {
            assert!(fit.assumptions.contains(assumption), "{assumption}");
        }

        let conflict = with_library(
            &RUNG_FIT.replace("theta = 3", "theta = 101"),
            &[("rungs", RUNGS)],
        );
        assert!(conflict.diagnostics.is_empty());
        assert_eq!(
            conflict.findings["agreement"].disposition.class_key(),
            "conflict"
        );

        // Only the selection and what it refers to are in scope.
        let unselected = with_library(
            &RUNG_FIT.replace("agreement : cal_a ~", "agreement : cal_b ~"),
            &[("rungs", RUNGS)],
        );
        assert_eq!(codes(&unselected), [Code::UnresolvedName]);
        assert!(unselected.findings.is_empty());
        let missing = with_library(
            &RUNG_FIT.replace(
                "import rungs (cal_a, demo.cal)",
                "import rungs (cal_a, demo.cal, cal_z)",
            ),
            &[("rungs", RUNGS)],
        );
        assert_eq!(codes(&missing), [Code::UnresolvedName]);
    }

    const LIGHT: &str = "import std.statistics
import std.cosmology.recombination

assumption stat.g : StatisticalModel

role demo.c : m/s
measurement speed : demo.c as m/s {
  value 299792458 m/s
  noise gaussian(sigma = 1 m/s) assuming stat.g
}

theory light {
  v : m/s
  predict demo.c = v
}

compare c : speed ~ light.demo.c
  at     v = std.core.c
  accept chi2 <= 1
  by gaussian_ldlt

claim light_second : std.core.c * 1 s == 299792458 m
  by exact_rational
";

    const SOUND_HORIZON: &str = "
claim sound_horizon : 146 Mpc < r_d_comoving(1 / 1060.94, 0.02237, 0.1430, 0.000041837, 0.000024728, 0.6736)
  assuming ontology.cold_dark_matter, ontology.standard_neutrinos_neff3046, ontology.standard_bbn_recombination, regime.flat_lcdm_background
  by certified_quadrature
";

    #[test]
    fn entry_obligation_may_take_a_prelude_name() {
        // The imported sound horizon reads `std.core`'s `c`, not the entry's comparison of that name.
        let pass = with_library(&format!("{LIGHT}{SOUND_HORIZON}"), &[]);
        assert!(pass.diagnostics.is_empty(), "{:?}", pass.diagnostics);
        assert_eq!(pass.findings["c"].disposition.class_key(), "compared");
        assert_eq!(pass.findings["c"].measures["chi2"], "0");
        for claim in ["light_second", "sound_horizon"] {
            assert_eq!(
                pass.findings[claim].disposition.class_key(),
                "conditional_result",
                "{claim}"
            );
        }
        let plain = with_library(&LIGHT.replace("compare c :", "compare light_check :"), &[]);
        assert!(plain.diagnostics.is_empty(), "{:?}", plain.diagnostics);
        assert_eq!(plain.findings["light_check"].measures["chi2"], "0");

        let conflict = with_library(&LIGHT.replace("v = std.core.c", "v = 3e8 m/s"), &[]);
        assert!(conflict.diagnostics.is_empty());
        assert_eq!(conflict.findings["c"].disposition.class_key(), "conflict");

        // Unqualified, `c` is now the entry's comparison, which is not a value.
        let bare = with_library(&LIGHT.replace("v = std.core.c", "v = c"), &[]);
        assert_eq!(codes(&bare), [Code::UnresolvedName]);
        // Two entry declarations of one name are still duplicates.
        let twice = with_library(&format!("{LIGHT}\ndef c = 1\n"), &[]);
        assert_eq!(codes(&twice), [Code::DuplicateDefinition]);
        let selected = with_library(&format!("import std.core (c)\n{LIGHT}"), &[]);
        assert_eq!(codes(&selected), [Code::DuplicateDefinition]);
    }

    #[test]
    fn imported_upstream_obligations_gate_entry_obligations() {
        let pass = with_library(DOWNSTREAM, &[("lib.up", UPSTREAM_LIB)]);
        assert!(pass.diagnostics.is_empty(), "{:?}", pass.diagnostics);
        assert_eq!(
            pass.findings.keys().collect::<Vec<_>>(),
            vec!["down_check"],
            "only entry obligations are reported"
        );
        assert_eq!(
            pass.findings["down_check"].disposition.class_key(),
            "compared"
        );
        assert!(pass.findings["down_check"].assumptions.contains("calib.up"));

        let conflict = with_library(
            DOWNSTREAM,
            &[("lib.up", &UPSTREAM_LIB.replace("theta = 1", "theta = 9"))],
        );
        assert_eq!(
            blocked_by(&conflict, "down_check"),
            (
                RefusalReason::BlockedByUpstream,
                Some("up_check".to_string())
            )
        );
        assert!(!conflict.findings.contains_key("up_check"));
    }

    #[test]
    fn every_non_passing_upstream_blocks_its_dependents() {
        let limited = LINEAGE.replace(
            "  assuming calib.anchor\n",
            "  assuming calib.anchor\n  bounded drift : abs(delta) <= 10 along ones\n",
        );
        let cases = [
            (limited.replace("theta = 1\n  accept", "theta = 5\n  accept"), "systematics_limited"),
            (
                limited
                    .replace("<= 10 along", "<= inf along")
                    .replace("theta = 1\n  accept", "theta = 5\n  accept"),
                "non_identifiable",
            ),
            (
                LINEAGE.replace(
                    "  value 1\n  noise gaussian(sigma = 1) assuming stat.g\n  assuming calib.anchor",
                    "  value 1\n  noise gaussian(sigma = 1) assuming stat.g\n  assuming calib.anchor\n  select mask covariate 0 > 1",
                ),
                "unassessed",
            ),
        ];
        for (src, class) in cases {
            let report = run(&src);
            assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
            assert_eq!(
                report.findings["upstream_check"].disposition.class_key(),
                class,
                "{:?}",
                report.findings["upstream_check"]
            );
            assert_eq!(
                blocked_by(&report, "downstream_check"),
                (
                    RefusalReason::BlockedByUpstream,
                    Some("upstream_check".to_string())
                ),
                "{class}"
            );
        }
    }

    #[test]
    fn lineage_through_bridges_and_defs_reaches_upstream_obligations() {
        let relayed = LINEAGE.replace(
            "theory level {\n",
            "role demo.r : Dimensionless\nprediction relayed : demo.r as Dimensionless {\n  value 0\n  derived from upstream_check\n}\n\ndef relay = 0 * relayed\n\ntheory level {\n",
        );
        let through_bridge = relayed.replace(
            "  predict demo.b",
            "  predict demo.r = theta + relay\n  predict demo.b",
        );
        for lineage in ["relay", "level.demo.r"] {
            let src = through_bridge.replace(
                "  derived from upstream_check\n}\n\ncompare downstream_check",
                &format!("  derived from {lineage}\n}}\n\ncompare downstream_check"),
            );
            let report = run(&src);
            assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
            assert_eq!(
                report.findings["downstream_check"].disposition.class_key(),
                "compared",
                "{lineage}"
            );
            let conflict = run(&src.replace("  at     theta = 1\n", "  at     theta = 5\n"));
            assert_eq!(
                blocked_by(&conflict, "downstream_check"),
                (
                    RefusalReason::BlockedByUpstream,
                    Some("upstream_check".to_string())
                ),
                "{lineage}"
            );
        }
    }

    #[test]
    fn derived_from_inherits_upstream_conditioning() {
        let src = "import std.statistics

assumption stat.g          : StatisticalModel
assumption ontology.unseen : PhysicalOntology

role demo.a : Dimensionless
inference conditioned_fit : demo.a as Dimensionless {
  value 1
  noise gaussian(sigma = 1) assuming stat.g
  conditioned on fiducial requires ontology.unseen
}

role demo.b : Dimensionless
inference relayed : demo.b as Dimensionless {
  value 1
  noise gaussian(sigma = 1) assuming stat.g
  derived from conditioned_fit
}

theory level {
  theta : Dimensionless
  predict demo.b = theta
}

compare relayed_check : relayed ~ level.demo.b
  at     theta = 1
  accept chi2 <= 4
  by gaussian_ldlt
";
        let report = run(src);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        assert_eq!(
            blocked_by(&report, "relayed_check"),
            (
                RefusalReason::IncompatibleConditioning,
                Some("ontology.unseen".to_string())
            )
        );
        let granted = run(&src.replace(
            "  theta : Dimensionless\n",
            "  theta : Dimensionless\n  assume ontology.unseen\n",
        ));
        assert_eq!(
            granted.findings["relayed_check"].disposition.class_key(),
            "compared"
        );
    }

    #[test]
    fn derived_from_an_obligation_inherits_its_ontology() {
        let conditioned = LINEAGE
            .replace(
                "role demo.a : Dimensionless\nmeasurement anchor : demo.a as Dimensionless {\n  value 1\n",
                "role demo.a : Dimensionless\ninference anchor : demo.a as Dimensionless {\n  value 1\n  conditioned on fiducial requires ontology.unseen\n",
            )
            .replace(
                "  predict demo.a = theta",
                "}\ntheory granting extends level {\n  assume ontology.unseen\n  predict demo.a = theta\n}\ntheory downstream_level extends level {",
            )
            .replace("~ level.demo.a", "~ granting.demo.a")
            .replace("~ level.demo.b", "~ downstream_level.demo.b")
            .replace("measurement downstream", "inference downstream");
        let report = run(&conditioned);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        assert_eq!(
            report.findings["upstream_check"].disposition.class_key(),
            "compared"
        );
        assert_eq!(
            blocked_by(&report, "downstream_check"),
            (
                RefusalReason::IncompatibleConditioning,
                Some("ontology.unseen".to_string())
            )
        );
        let granted = run(&conditioned.replace(
            "theory level {\n  theta : Dimensionless\n",
            "theory level {\n  theta : Dimensionless\n  assume ontology.unseen\n",
        ));
        assert_eq!(
            granted.findings["downstream_check"].disposition.class_key(),
            "compared"
        );
        for lineage in ["granting", "granting.demo.a"] {
            let through = run(&conditioned
                .replace("  conditioned on fiducial requires ontology.unseen\n", "")
                .replace(
                    "derived from upstream_check",
                    &format!("derived from {lineage}"),
                ));
            assert_eq!(
                blocked_by(&through, "downstream_check"),
                (
                    RefusalReason::IncompatibleConditioning,
                    Some("ontology.unseen".to_string())
                ),
                "{lineage}"
            );
        }
    }

    #[test]
    fn imported_theory_aliases_keep_their_bridges() {
        let lib = "import std.statistics

assumption stat.m    : StatisticalModel
assumption calib.aux : CalibrationAndInstrument

role demo.aux : Dimensionless
measurement aux : demo.aux as Dimensionless {
  value 0
  noise gaussian(sigma = 1) assuming stat.m
  assuming calib.aux
}

role demo.rec : Dimensionless
measurement obs : demo.rec as Dimensionless {
  value 3
  noise gaussian(sigma = 1) assuming stat.m
}

theory th {
  theta : Dimensionless
  predict demo.rec = theta + 0 * aux
}

theory echo {
  theta : Dimensionless
  predict demo.rec = 0 * theta + obs
}

";
        let entry = "import mlib
import mlib (th as th2, echo as echo2)

compare agreement : obs ~ th2
  at     theta = 3
  accept chi2 <= 1
  by consistency_graph

compare circular : obs ~ echo2
  at     theta = 0
  accept chi2 <= 1
  by consistency_graph
";
        let report = with_library(entry, &[("mlib", lib)]);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        assert!(
            report.findings["agreement"]
                .assumptions
                .contains("calib.aux")
        );
        assert_eq!(
            blocked_by(&report, "circular").0,
            RefusalReason::CircularCalibration
        );
    }
}
