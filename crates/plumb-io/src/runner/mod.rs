use plumb_check::audit::AuditMode;
#[doc(hidden)]
pub mod camb;
#[doc(hidden)]
pub mod class;
pub mod doc;
mod experiments;
pub use experiments::{ExperimentPlan, experiments};
pub mod forecast;
pub mod inspect;
pub mod inspection;
pub mod lean;
pub mod lineage;
#[doc(hidden)]
pub mod memo;
pub mod modules;
mod replay;
pub use replay::{ReplayOptions, ReplayResult, ReplayStatus, run_replay};

pub use memo::{
    BUILD_ID, CacheBucketStatus, CacheCleanReport, CacheStatus, cache_clean, cache_status,
};

use crate::evidence::{EvidenceError, ReceiptMetadata, build_receipt, write_receipt_atomic};
use crate::loader::{
    DataConfig, LoadedProgram, LoaderError, Lockfile, STD_LOCK, VerifiedLibrary, embedded_std,
    find_workspace_root_for_file, load_and_verify_lockfile, load_audit_program_in, load_program_in,
    lockfile_for, verify_embedded_std_lock,
};
use plumb_check::Report;
use plumb_check::module_cache::ReplaySession;
use plumb_domain::json::{StrictJsonError, parse_json_strict};
use plumb_domain::verdict::AuditInputs;
use plumb_domain::{ComparisonVerdict, ExecutionState, IntervalBound, Measure, Receipt};
use plumb_evaluate::compare_receipts;
use plumb_report::render_markdown;
use plumb_stdlib::{EMBEDDED_STD, EMBEDDED_STD_LOCK};
use plumb_syntax::ast::ItemKind;
use plumb_syntax::diag::{Diagnostic, HoleInfo, Severity, render as render_diag};
use plumb_syntax::span::SourceFile;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use thiserror::Error;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StructuredDiagnostic {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub code: Option<String>,
    pub severity: String,
    pub message: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub help: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub file: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub line: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub column: Option<u32>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub hole: Option<Box<HoleInfo>>,
    pub rendered: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StaticErrorReport {
    pub status: String,
    pub exit_code: i32,
    pub message: String,
    pub diagnostics: Vec<StructuredDiagnostic>,
}

pub fn structure_diagnostics(
    diags: &[Diagnostic],
    sources: &[SourceFile],
) -> Vec<StructuredDiagnostic> {
    diags
        .iter()
        .map(|d| {
            let source = sources.iter().find(|f| f.id == d.primary.span.file);
            let loc = source.map(|f| f.line_col(d.primary.span.start));
            StructuredDiagnostic {
                code: Some(d.code.as_str()),
                severity: match d.severity {
                    Severity::Error => "error",
                    Severity::Warning => "warning",
                }
                .to_string(),
                message: d.message.clone(),
                help: d.help.clone(),
                file: source.map(|f| f.name.clone()),
                line: loc.map(|(line, _)| line),
                column: loc.map(|(_, col)| col),
                hole: d.hole.clone(),
                rendered: render_diag(d, sources),
            }
        })
        .collect()
}

pub fn write_diagnostics_atomic(
    out_dir: &Path,
    report: &StaticErrorReport,
    force: bool,
) -> Result<(), RunnerError> {
    prepare_output_dir(out_dir, force)?;
    #[cfg(unix)]
    let _lock = lock_output_dir(out_dir)?;
    if !force && out_dir.join("receipt.json").exists() {
        return Err(EvidenceError::AttemptExists(out_dir.display().to_string()).into());
    }
    let mut bytes = serde_json::to_vec_pretty(report)?;
    bytes.push(b'\n');
    let mut tmp = tempfile::NamedTempFile::new_in(out_dir)?;
    tmp.write_all(&bytes)?;
    tmp.as_file().sync_all()?;
    tmp.persist(out_dir.join("diagnostics.json"))
        .map_err(|e| e.error)?;
    // A forced replacement must not leave the previous successful attempt
    // looking like evidence for the draft that just failed.
    let receipt = out_dir.join("receipt.json");
    if force && report.diagnostics.iter().any(|d| d.hole.is_some()) && receipt.is_file() {
        fs::remove_file(receipt)?;
        let report = out_dir.join("report.md");
        if report.is_file() {
            fs::remove_file(report)?;
        }
    }
    Ok(())
}

fn prepare_output_dir(dir: &Path, force: bool) -> Result<(), RunnerError> {
    if let Some(parent) = dir.parent().filter(|p| !p.as_os_str().is_empty()) {
        fs::create_dir_all(parent)?;
    }
    match fs::create_dir(dir) {
        Ok(()) => Ok(()),
        Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => {
            if force && dir.symlink_metadata()?.is_dir() {
                return Ok(());
            }
            Err(EvidenceError::AttemptExists(dir.display().to_string()).into())
        }
        Err(err) => Err(err.into()),
    }
}

#[cfg(unix)]
fn lock_output_dir(dir: &Path) -> Result<fs::File, RunnerError> {
    let lock = fs::File::open(dir)?;
    lock.lock()?;
    Ok(lock)
}

#[derive(Debug, Error)]
pub enum RunnerError {
    #[error("i/o error at {path}: {source}")]
    IoPath {
        path: String,
        #[source]
        source: std::io::Error,
    },
    #[error("i/o error: {0}")]
    Io(#[from] std::io::Error),
    #[error(transparent)]
    Loader(#[from] LoaderError),
    #[error(transparent)]
    StrictJson(#[from] StrictJsonError),
    #[error(transparent)]
    Evidence(#[from] EvidenceError),
    #[error("serialization error: {0}")]
    Json(#[from] serde_json::Error),
    #[error("check failed for `{path}`:\n{rendered}")]
    Diagnostics {
        path: String,
        rendered: String,
        diagnostics: Vec<StructuredDiagnostic>,
    },
    #[error("validation error: {0}")]
    Validation(String),
}

impl RunnerError {
    pub fn exit_code(&self) -> i32 {
        match self {
            RunnerError::Loader(e) => e.exit_code(),
            RunnerError::IoPath { .. }
            | RunnerError::StrictJson(_)
            | RunnerError::Diagnostics { .. }
            | RunnerError::Validation(_)
            | RunnerError::Evidence(EvidenceError::AttemptExists(_)) => 2,
            RunnerError::Evidence(_) | RunnerError::Io(_) | RunnerError::Json(_) => 3,
        }
    }

    pub fn to_static_error_report(&self) -> StaticErrorReport {
        let exit_code = self.exit_code();
        match self {
            RunnerError::Diagnostics {
                rendered,
                diagnostics,
                ..
            } => StaticErrorReport {
                status: "error".into(),
                exit_code,
                message: rendered.clone(),
                diagnostics: diagnostics.clone(),
            },
            other => {
                let message = other.to_string();
                StaticErrorReport {
                    status: "error".into(),
                    exit_code,
                    message: message.clone(),
                    diagnostics: vec![StructuredDiagnostic {
                        code: None,
                        severity: "error".into(),
                        message: message.clone(),
                        help: Vec::new(),
                        file: None,
                        line: None,
                        column: None,
                        hole: None,
                        rendered: message,
                    }],
                }
            }
        }
    }

    pub fn is_lock_error(&self) -> bool {
        matches!(self, Self::Loader(error) if error.is_lock_error())
    }

    pub fn is_attempt_exists(&self) -> bool {
        matches!(self, Self::Evidence(EvidenceError::AttemptExists(_)))
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CheckRun {
    pub report: Report,
    pub receipt: Receipt,
    /// Display text for the loaded referee's cuts. A receipt alone lacks these declarations.
    #[serde(skip)]
    pub declared_limits: BTreeMap<String, String>,
    #[serde(skip)]
    pub sources: Vec<SourceFile>,
    #[serde(skip)]
    pub modules: modules::ModuleStats,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ValidationSummary {
    pub root: String,
    pub modules: usize,
    pub artifacts: usize,
    pub findings: usize,
}

pub fn default_std_root() -> Option<PathBuf> {
    let local = PathBuf::from("std");
    if local.is_dir() { Some(local) } else { None }
}

#[derive(Clone, Copy)]
pub struct BackendPin<'a> {
    pub executable: &'a Path,
    pub sha256: Option<&'a str>,
}

#[derive(Clone, Copy)]
pub struct CambPin<'a> {
    pub executable: BackendPin<'a>,
    pub template_sha256: Option<&'a str>,
}

#[derive(Clone, Copy)]
pub enum BoltzmannPin<'a> {
    Class(BackendPin<'a>),
    Camb(CambPin<'a>),
}

#[derive(Clone, Copy)]
pub struct RunOptions<'a> {
    /// The standard library root to load instead of the embedded one.
    pub std_root: Option<&'a Path>,
    /// Where to write the attempt's receipt and report.
    pub out_dir: Option<&'a Path>,
    pub parent: Option<&'a Path>,
    pub boltzmann: Option<BoltzmannPin<'a>>,
    pub fix: Option<&'a Path>,
    pub cache: bool,
    pub locked: bool,
    pub offline: bool,
    pub force: bool,
}

impl Default for RunOptions<'_> {
    fn default() -> Self {
        Self {
            std_root: None,
            out_dir: None,
            parent: None,
            boltzmann: None,
            fix: None,
            cache: true,
            locked: false,
            offline: false,
            force: false,
        }
    }
}

pub struct AuditSelection<'a> {
    pub theory: Option<&'a str>,
    pub scope: Option<&'a str>,
    pub witness: Option<&'a Path>,
}

pub fn run_check(target: &Path, options: RunOptions) -> Result<CheckRun, RunnerError> {
    run_check_in(target, options, &mut modules::CheckCache::default())
}

/// Runs a check that reuses and records checked modules in `cache`.
pub fn run_check_in(
    target: &Path,
    options: RunOptions,
    cache: &mut modules::CheckCache,
) -> Result<CheckRun, RunnerError> {
    check_in(target, options, cache, None)
}

fn check_in(
    target: &Path,
    options: RunOptions,
    cache: &mut modules::CheckCache,
    inspect: Option<&mut inspection::Requirements>,
) -> Result<CheckRun, RunnerError> {
    let RunOptions {
        std_root,
        locked,
        offline,
        ..
    } = options;
    if options.boltzmann.is_some() {
        return Err(RunnerError::Validation(
            "Boltzmann point evidence requires an audit theory and frozen scope".into(),
        ));
    }
    if options.fix.is_some() {
        return Err(RunnerError::Validation(
            "`--fix` requires `plumb audit` with a theory and frozen scope".into(),
        ));
    }
    let predecessor = load_parent(options.parent)?;
    prepare_embedded_std(target, options.cache)?;
    let mut loaded = load_program_in(target, std_root, locked, offline, cache.artifacts())?;
    let entry = loaded.parses.get(&loaded.entry_file);
    if entry.module.items.iter().any(|item| {
        matches!(
            item.kind,
            ItemKind::Audit {
                experiment: Some(_),
                ..
            }
        )
    }) {
        experiments::check_parse(target, &loaded.entry_file, &entry)?;
        if let Some(plan) = experiments::select(&entry, None, false)? {
            return experiment_in(
                target,
                NamedAudit::Entry(&plan.name),
                options,
                cache,
                inspect,
            );
        }
    }
    let disk = memo::DiskMemo::open(&loaded.workspace_root, options.cache);
    let certificates = cache.certificates();
    let warm = memo::WarmMemo {
        disk: disk.as_ref(),
        memory: certificates.as_deref(),
    };
    let session = warm.session();
    let before = cache.stats;
    let report = match plumb_check::ParsedProgram::read(
        std::slice::from_ref(&loaded.entry_file),
        &loaded.modules,
        None,
        &mut loaded.parses,
    ) {
        Ok(parsed) => match parsed.prepare(&loaded.store, None) {
            Ok(mut prepared) => {
                cache.seed(&mut prepared, &mut loaded, "", disk.as_ref(), &session);
                let report = lean::check_prepared(
                    &prepared,
                    &loaded.store,
                    &loaded.workspace_root,
                    None,
                    &session,
                    &ReplaySession::default(),
                );
                if let Some(inspect) = inspect {
                    let theory = entry.module.items.iter().find_map(|item| match &item.kind {
                        ItemKind::Audit { theory, .. } => Some(theory.dotted()),
                        _ => None,
                    });
                    inspect.record(&prepared.program, theory.as_deref(), &report);
                }
                report
            }
            Err(d) => plumb_check::empty_report(d),
        },
        Err(d) => plumb_check::empty_report(d),
    };
    let (hits, _) = warm.persist(&session);
    let mut run = finish_run(target, options, loaded, report, predecessor, hits, None)?;
    run.modules = cache.stats.since(before);
    Ok(run)
}

pub fn run_audit(
    target: &Path,
    selection: AuditSelection<'_>,
    options: RunOptions,
) -> Result<CheckRun, RunnerError> {
    run_audit_in(
        target,
        selection,
        options,
        &mut modules::CheckCache::default(),
    )
}

/// Runs an audit that reuses and records checked modules in `cache`.
pub fn run_audit_in(
    target: &Path,
    selection: AuditSelection<'_>,
    options: RunOptions,
    cache: &mut modules::CheckCache,
) -> Result<CheckRun, RunnerError> {
    let before = cache.stats;
    let mut run = audit_in(target, selection, None, options, cache, None)?;
    run.modules = cache.stats.since(before);
    Ok(run)
}

pub fn run_experiment_in(
    target: &Path,
    name: &str,
    options: RunOptions,
    cache: &mut modules::CheckCache,
) -> Result<CheckRun, RunnerError> {
    experiment_in(target, NamedAudit::Scope(name), options, cache, None)
}

#[derive(Clone, Copy)]
enum NamedAudit<'a> {
    Entry(&'a str),
    Scope(&'a str),
}

impl<'a> NamedAudit<'a> {
    fn name(self) -> &'a str {
        match self {
            Self::Entry(name) | Self::Scope(name) => name,
        }
    }
}

fn experiment_in(
    target: &Path,
    case: NamedAudit<'_>,
    options: RunOptions,
    cache: &mut modules::CheckCache,
    inspect: Option<&mut inspection::Requirements>,
) -> Result<CheckRun, RunnerError> {
    let before = cache.stats;
    let selection = AuditSelection {
        theory: None,
        scope: None,
        witness: None,
    };
    let mut run = audit_in(target, selection, Some(case), options, cache, inspect)?;
    run.modules = cache.stats.since(before);
    Ok(run)
}

struct AuditRequest {
    inputs: AuditInputs,
    experiment: Option<ExperimentPlan>,
    repeated_fixed: BTreeMap<String, String>,
    witness: Option<BTreeMap<String, String>>,
    fixed: Option<BTreeMap<String, String>>,
}

impl AuditRequest {
    fn read(
        target: &Path,
        loaded: &mut LoadedProgram,
        selection: AuditSelection<'_>,
        case: Option<NamedAudit<'_>>,
        options: RunOptions,
    ) -> Result<Self, RunnerError> {
        let entry = loaded.parses.get(&loaded.entry_file);
        experiments::check_parse(target, &loaded.entry_file, &entry)?;
        let experiment = experiments::select(
            &entry,
            case.map(NamedAudit::name),
            selection.theory.is_some() && selection.scope.is_some(),
        )?;
        let entry_checks = matches!(case, Some(NamedAudit::Entry(_)))
            && entry.module.items.iter().any(|item| {
                matches!(
                    item.kind,
                    ItemKind::Claim { .. } | ItemKind::Compare { .. } | ItemKind::Fit(_)
                )
            });
        let (theory, scope) = if let Some(plan) = &experiment {
            if selection.theory.is_some()
                || selection.scope.is_some()
                || selection.witness.is_some()
                || options.fix.is_some()
                || options.boltzmann.is_some()
            {
                return Err(RunnerError::Validation(
                    "a named audit supplies its own theory, scope, fixed values and witness".into(),
                ));
            }
            loaded.inputs_sha256 = crate::evidence::sha256_hex(&serde_json::to_vec(&(
                &loaded.inputs_sha256,
                if entry_checks {
                    "experiment_with_entry_checks"
                } else {
                    "experiment"
                },
                &plan.name,
            ))?);
            (
                plan.theory.as_str(),
                std::borrow::Cow::Borrowed(plan.scope.as_str()),
            )
        } else {
            select_audit(&entry, &selection)?
        };
        let scope = scope.as_ref();
        let read = |path: &Path| {
            fs::read(path).map_err(|source| RunnerError::IoPath {
                path: path.display().to_string(),
                source,
            })
        };
        let witness_bytes = match &experiment {
            Some(plan) => plan.witness_bytes(target)?,
            None => selection.witness.map(read).transpose()?,
        };
        let experiments::Witness {
            seed: witness,
            repeated_fixed,
        } = experiments::witness(witness_bytes.as_deref(), experiment.as_ref())?;
        let fix_bytes = if let Some(plan) = &experiment {
            (!plan.fixed.is_empty())
                .then(|| serde_json::to_vec(&plan.fixed))
                .transpose()?
        } else {
            options.fix.map(read).transpose()?
        };
        let fixed = fix_bytes
            .as_deref()
            .map(|bytes| parse_json_strict::<BTreeMap<String, String>>(bytes, "fix"))
            .transpose()?;
        let witness_sha = witness_bytes.as_deref().map(crate::evidence::sha256_hex);
        let fix_sha = fix_bytes.as_deref().map(crate::evidence::sha256_hex);
        loaded.inputs_sha256 = if let Some(fix_sha) = fix_sha.as_deref() {
            let inputs = (
                &loaded.inputs_sha256,
                theory,
                scope,
                witness_sha.as_deref(),
                fix_sha,
            );
            crate::evidence::sha256_hex(&serde_json::to_vec(&inputs)?)
        } else {
            let inputs = (&loaded.inputs_sha256, theory, scope, witness_sha.as_deref());
            crate::evidence::sha256_hex(&serde_json::to_vec(&inputs)?)
        };
        let inputs = AuditInputs {
            theory: theory.to_owned(),
            scope: scope.to_owned(),
            entry_checks,
            witness_sha256: witness_sha,
            fix_sha256: fix_sha,
        };
        Ok(Self {
            inputs,
            experiment,
            repeated_fixed,
            witness,
            fixed,
        })
    }

    fn record(
        &self,
        prepared: &plumb_check::Prepared,
    ) -> Result<Option<plumb_domain::verdict::ExperimentRecord>, RunnerError> {
        self.experiment
            .as_ref()
            .map(|plan| plan.record(prepared, &self.repeated_fixed))
            .transpose()
    }

    fn audit(&self) -> plumb_check::audit::Audit<'_> {
        plumb_check::audit::Audit {
            theory: &self.inputs.theory,
            scope: &self.inputs.scope,
            witness: self.witness.as_ref(),
            fixed: self.fixed.as_ref(),
            mode: AuditMode::Search,
        }
    }
}

fn audit_in(
    target: &Path,
    selection: AuditSelection<'_>,
    case: Option<NamedAudit<'_>>,
    options: RunOptions,
    cache: &mut modules::CheckCache,
    inspect: Option<&mut inspection::Requirements>,
) -> Result<CheckRun, RunnerError> {
    let RunOptions {
        std_root,
        locked,
        offline,
        ..
    } = options;
    let predecessor = load_parent(options.parent)?;
    prepare_embedded_std(target, options.cache)?;
    let mut loaded = load_audit_program_in(
        target,
        std_root,
        selection.scope,
        case.map(NamedAudit::name),
        locked,
        offline,
        cache.artifacts(),
    )?;
    let request = AuditRequest::read(target, &mut loaded, selection, case, options)?;
    audit_loaded(
        target,
        loaded,
        request,
        options,
        cache,
        inspect.map(|req| {
            move |program: &plumb_syntax::ir::ElaboratedProgram, theory: &str, report: &Report| {
                req.record(program, Some(theory), report)
            }
        }),
        predecessor,
    )
}

fn audit_loaded(
    target: &Path,
    mut loaded: LoadedProgram,
    request: AuditRequest,
    options: RunOptions<'_>,
    cache: &mut modules::CheckCache,
    inspect: Option<impl FnOnce(&plumb_syntax::ir::ElaboratedProgram, &str, &Report)>,
    predecessor: Option<ParentReceipt>,
) -> Result<CheckRun, RunnerError> {
    let locked = options.locked;
    let audit = request.audit();
    let (theory, scope) = (audit.theory, audit.scope);
    let witness_sha = &request.inputs.witness_sha256;
    let fix_sha = &request.inputs.fix_sha256;
    let workspace_lock_sha256 = loaded.workspace_lock_sha256.clone().or_else(|| {
        fs::read(loaded.workspace_root.join("plumb.lock"))
            .ok()
            .map(|bytes| crate::evidence::sha256_hex(&bytes))
    });
    let finish = |loaded, report, hits, limits| {
        let mut run = finish_run(
            target,
            options,
            loaded,
            report,
            predecessor,
            hits,
            Some(request.inputs.clone()),
        )?;
        run.declared_limits = limits;
        Ok(run)
    };
    let disk = memo::DiskMemo::open(&loaded.workspace_root, options.cache);
    if let Some(pin) = options.boltzmann {
        if locked {
            let (executable, flag) = match pin {
                BoltzmannPin::Class(pin) => (pin, "--class-sha256"),
                BoltzmannPin::Camb(pin) => (pin.executable, "--camb-sha256"),
            };
            if executable.sha256.is_none() {
                return Err(RunnerError::Validation(format!(
                    "`--locked` requires `{flag}` to pin the backend executable"
                )));
            }
        }
        if audit.witness.is_some() || audit.fixed.is_some() {
            return Err(RunnerError::Validation(
                "a backend point uses only the singleton parameters declared by its theory".into(),
            ));
        }
        let warm = memo::WarmMemo::disk(disk.as_ref());
        let session = warm.session();
        let report = class::audit(&mut loaded, theory, scope, pin, disk.as_ref(), &session)?;
        let (hits, _) = warm.persist(&session);
        return finish(loaded, report, hits, BTreeMap::new());
    }

    let (std_lock_sha256, inputs_sha256) =
        (loaded.std_lock_sha256.clone(), loaded.inputs_sha256.clone());
    let cache_input = memo::AuditCacheInput {
        std_lock_sha256: &std_lock_sha256,
        inputs_sha256: &inputs_sha256,
        workspace_lock_sha256: workspace_lock_sha256.as_deref(),
        theory,
        scope,
        witness_sha256: witness_sha.as_deref(),
        fix_sha256: fix_sha.as_deref(),
        locked,
        backend_tag: "native",
    };

    // Requirements need the resolved declarations even on an authenticated report hit.
    if inspect.is_none()
        && let Some(disk) = disk.as_ref()
        && let Some(pack) = disk.scope_pack(&cache_input)
        && !pack.has_lean_claims
        && let Some((report, limits)) = disk.audit_report(&cache_input, &pack.ir_sha256)
    {
        return finish(loaded, report, Vec::new(), limits);
    }

    crate::loader::warm_std_parses(&loaded.modules);
    let parsed = plumb_check::ParsedProgram::read(
        std::slice::from_ref(&loaded.entry_file),
        &loaded.modules,
        Some(scope),
        &mut loaded.parses,
    )
    .map_err(|d| preparation_error(target, &loaded, None, d))?;
    let preparation = if request.inputs.entry_checks {
        parsed.prepare_entry_check(&loaded.store, &audit)
    } else {
        parsed.prepare(&loaded.store, Some(&audit))
    };
    let mut prepared =
        preparation.map_err(|d| preparation_error(target, &loaded, Some(&audit), d))?;
    let record = request.record(&prepared)?;
    let lean_claims = has_lean_claims(&prepared);
    if !lean_claims
        && let Some(disk) = disk.as_ref()
        && let Some((report, limits)) = disk.audit_report(&cache_input, &prepared.program.ir_sha256)
    {
        if let Some(inspect) = inspect {
            inspect(&prepared.program, theory, &report);
        }
        if report.scope_id.is_some() {
            disk.save_scope_pack(
                &cache_input,
                &report.ir_sha256,
                false,
                &std::collections::BTreeSet::new(),
            );
        }
        return finish(loaded, report, Vec::new(), limits);
    }

    let certificates = cache.certificates();
    let warm = memo::WarmMemo {
        disk: disk.as_ref(),
        memory: certificates.as_deref(),
    };
    let session = warm.session();
    let selection = serde_json::to_string(&(
        "audit",
        request.inputs.entry_checks,
        theory,
        scope,
        witness_sha.as_deref(),
        fix_sha.as_deref(),
    ))
    .expect("audit selection serializes");
    cache.seed(
        &mut prepared,
        &mut loaded,
        &selection,
        disk.as_ref(),
        &session,
    );
    let replays = cache.replays(&loaded, disk.as_ref());
    let replay_session = replays.session();
    let mut report = lean::check_prepared(
        &prepared,
        &loaded.store,
        &loaded.workspace_root,
        Some(&audit),
        &session,
        &replay_session,
    );
    if let Some(summary) = &mut report.audit_summary {
        summary.experiment = record;
    }
    if let Some(inspect) = inspect {
        inspect(&prepared.program, theory, &report);
    }
    replays.persist(&replay_session);
    cache.stats.baseline_replays_reused += replay_session.reused();
    let (hits, keys) = warm.persist(&session);
    let limits = inspection::declared_limits(&prepared.program, scope);
    let has_errors = report
        .diagnostics
        .iter()
        .any(|d| d.severity == Severity::Error);
    if !has_errors && let Some(disk) = disk.as_ref() {
        if report.scope_id.is_some() {
            disk.save_scope_pack(&cache_input, &report.ir_sha256, lean_claims, &keys);
        }
        if !lean_claims {
            disk.save_audit_report(&cache_input, &report, &limits);
        }
    }
    finish(loaded, report, hits, limits)
}

/// Establishes the embedded standard library for this run: in full once per build when the
/// private cache holds no authenticated seal of it, and in full in this process whenever the
/// run disables the cache, whatever seal the process accepted before.
fn prepare_embedded_std(target: &Path, cache: bool) -> Result<(), RunnerError> {
    let Some(disk) = cache
        .then(|| find_workspace_root_for_file(target).ok())
        .flatten()
        .and_then(|workspace| memo::DiskMemo::open(&workspace, true))
    else {
        crate::loader::verify_embedded_std_once()?;
        return Ok(());
    };
    let lock = crate::loader::embedded_std_lock_sha256();
    if let Some(facts) = disk.std_seal(lock) {
        crate::loader::trust_std_seal(facts);
    } else {
        let facts = crate::loader::verify_embedded_std_once()?;
        disk.save_std_seal(lock, facts);
    }
    Ok(())
}

fn has_lean_claims(prepared: &plumb_check::Prepared) -> bool {
    prepared.obligation_order().iter().any(|name| {
        prepared
            .program
            .resolved
            .claims
            .get(name)
            .is_some_and(|c| c.method.name.text == "lean")
    })
}

fn select_audit<'a>(
    entry: &'a plumb_syntax::parser::Parse,
    selection: &AuditSelection<'a>,
) -> Result<(&'a str, std::borrow::Cow<'a, str>), RunnerError> {
    let theory = if let Some(theory) = selection.theory {
        theory
    } else {
        let theories: Vec<_> = entry
            .module
            .items
            .iter()
            .filter_map(|item| match &item.kind {
                ItemKind::Theory { name, .. } => Some(name.text.as_str()),
                _ => None,
            })
            .collect();
        match theories.as_slice() {
            [only] => *only,
            [] => return Err(RunnerError::Validation(
                "this file declares no theories (available theories: none). Declare a `theory` or pass `--theory <name>` for an imported theory.".into(),
            )),
            _ => return Err(RunnerError::Validation(format!(
                "choose `--theory <name>`. Available theories: {}.", theories.join(", ")
            ))),
        }
    };
    let scope = selection.scope.map(std::borrow::Cow::Borrowed).or_else(|| {
        entry.module.items.iter().find_map(|item| match &item.kind {
            ItemKind::Audit { scope, .. } => Some(std::borrow::Cow::Owned(scope.dotted())),
            _ => None,
        })
    }).ok_or_else(|| RunnerError::Validation(
        "pass `--scope <name>` or add `audit <theory> against <scope>` to the file. Run `plumb list scopes` to see available scopes.".into(),
    ))?;
    Ok((theory, scope))
}

struct ParentReceipt {
    attempt_id: String,
    scope_id: Option<String>,
    std_lock_sha256: String,
}

fn load_parent(path: Option<&Path>) -> Result<Option<ParentReceipt>, RunnerError> {
    path.map(|p| {
        let receipt = load_receipt(p)?;
        if receipt.envelope.execution != ExecutionState::Completed {
            return Err(RunnerError::Validation(format!(
                "parent receipt `{}` did not complete execution",
                p.display()
            )));
        }
        Ok(ParentReceipt {
            attempt_id: receipt.envelope.attempt_id,
            scope_id: receipt.body.scope_id,
            std_lock_sha256: receipt.envelope.std_lock_sha256,
        })
    })
    .transpose()
}

fn preparation_error(
    target: &Path,
    loaded: &LoadedProgram,
    audit: Option<&plumb_check::audit::Audit<'_>>,
    diagnostics: Vec<Diagnostic>,
) -> RunnerError {
    let mut sources = vec![loaded.entry_file.clone()];
    sources.extend(loaded.modules.values().cloned());
    if let Some(audit) = audit {
        sources.extend(audit.input_sources());
    }
    RunnerError::Diagnostics {
        path: target.display().to_string(),
        rendered: diagnostics
            .iter()
            .map(|d| render_diag(d, &sources))
            .collect(),
        diagnostics: structure_diagnostics(&diagnostics, &sources),
    }
}

fn finish_run(
    target: &Path,
    options: RunOptions,
    loaded: LoadedProgram,
    report: Report,
    predecessor: Option<ParentReceipt>,
    hits: Vec<String>,
    audit: Option<AuditInputs>,
) -> Result<CheckRun, RunnerError> {
    let RunOptions { out_dir, force, .. } = options;
    let mut all_sources = vec![loaded.entry_file];
    all_sources.extend(loaded.modules.into_values());
    if report
        .diagnostics
        .iter()
        .any(|d| d.severity == Severity::Error)
    {
        let mut rendered = String::new();
        for d in &report.diagnostics {
            rendered.push_str(&render_diag(d, &all_sources));
        }
        if report
            .diagnostics
            .iter()
            .any(|d| d.code == plumb_syntax::diag::Code::InvalidDataArtifact)
        {
            for (id, f) in &report.findings {
                if let plumb_domain::Disposition::Blocked {
                    reason: plumb_domain::RefusalReason::MissingAsset,
                    detail,
                    ..
                } = &f.disposition
                {
                    rendered.push_str(&format!("{id}: Blocked(MissingAsset) — {detail}\n"));
                }
            }
        }
        return Err(RunnerError::Diagnostics {
            path: target.display().to_string(),
            rendered,
            diagnostics: structure_diagnostics(&report.diagnostics, &all_sources),
        });
    }

    let body = report.to_audit_body(None);
    let predecessor_attempt_id = match predecessor {
        Some(parent) => {
            if parent.scope_id != body.scope_id {
                return Err(RunnerError::Validation(format!(
                    "parent receipt scope {:?} does not match current run scope {:?}",
                    parent.scope_id, body.scope_id
                )));
            }
            if parent.std_lock_sha256 != loaded.std_lock_sha256 {
                return Err(RunnerError::Validation(format!(
                    "parent receipt std_lock_sha256 `{}` does not match current std lock `{}`",
                    parent.std_lock_sha256, loaded.std_lock_sha256
                )));
            }
            Some(parent.attempt_id)
        }
        None => None,
    };
    let mut receipt = build_receipt(
        ReceiptMetadata {
            predecessor_attempt_id,
            workspace_lock_sha256: loaded.workspace_lock_sha256,
            audit,
            target: target.display().to_string(),
            std_lock_sha256: loaded.std_lock_sha256,
            inputs_sha256: loaded.inputs_sha256,
            execution: ExecutionState::Completed,
        },
        body,
    )?;

    receipt.envelope.certificate_memo_hits = hits;
    if let Some(dir) = out_dir {
        let md = render_markdown(&receipt);
        prepare_output_dir(dir, force)?;
        #[cfg(unix)]
        let _lock = lock_output_dir(dir)?;
        let artifacts = ["receipt.json", "report.md"];
        for path in artifacts.map(|name| dir.join(name)) {
            match path.symlink_metadata() {
                Ok(meta) if !force || meta.is_dir() => {
                    return Err(EvidenceError::AttemptExists(path.display().to_string()).into());
                }
                Ok(_) => {}
                Err(err) if err.kind() == std::io::ErrorKind::NotFound => {}
                Err(err) => return Err(err.into()),
            }
        }
        let staged = tempfile::tempdir_in(dir)?;
        let attempt = staged.path().join("attempt");
        write_receipt_atomic(&attempt, &receipt, &md)?;
        for file in artifacts {
            fs::rename(attempt.join(file), dir.join(file))?;
        }
        let stale_diag = dir.join("diagnostics.json");
        if stale_diag.exists() {
            let _ = fs::remove_file(stale_diag);
        }
    }

    Ok(CheckRun {
        report,
        receipt,
        declared_limits: BTreeMap::new(),
        sources: all_sources,
        modules: modules::ModuleStats::default(),
    })
}

fn resolve_lock_target(
    path: &Path,
) -> Result<(PathBuf, &'static str, Option<&'static str>), RunnerError> {
    let dir = if path.is_file() {
        find_workspace_root_for_file(path)?
    } else {
        path.to_path_buf()
    };
    let is_std = dir.file_name().and_then(|s| s.to_str()) == Some("std");
    let (lock_name, prefix) = if is_std {
        ("lock.json", Some("std"))
    } else {
        ("plumb.lock", None)
    };
    Ok((dir, lock_name, prefix))
}

pub fn selected_std_parses(root: Option<&Path>) -> Result<plumb_check::ParseCache, RunnerError> {
    match root {
        Some(root) => Ok(load_and_verify_lockfile(root, STD_LOCK)?.parses),
        None => Ok(plumb_check::ParseCache::default()),
    }
}

pub fn lock_dir(root: &Path) -> Result<(PathBuf, Lockfile), RunnerError> {
    lock_dir_with_std(root, None, false)
}

pub fn check_lock_dir(root: &Path) -> Result<(PathBuf, Lockfile), RunnerError> {
    lock_dir_with_std(root, None, true)
}

pub fn lock_dir_with_std(
    root: &Path,
    std_root: Option<&Path>,
    check: bool,
) -> Result<(PathBuf, Lockfile), RunnerError> {
    let (dir, lock_name, prefix) = resolve_lock_target(root)?;
    if prefix.is_some() && std_root.is_some() {
        return Err(RunnerError::Validation(
            "a standard library uses its own core for locking. Omit --std here".into(),
        ));
    }
    let lock = lockfile_for(
        &dir,
        lock_name,
        prefix,
        check,
        selected_std_parses(std_root)?,
    )?;
    Ok((dir.join(lock_name), lock))
}

pub fn validate_dir(root: &Path) -> Result<ValidationSummary, RunnerError> {
    validate_dir_with_cache(root, true)
}

pub fn validate_dir_with_cache(root: &Path, cache: bool) -> Result<ValidationSummary, RunnerError> {
    validate_dir_with_options(root, cache, false)
}

pub fn validate_dir_with_options(
    root: &Path,
    cache: bool,
    offline: bool,
) -> Result<ValidationSummary, RunnerError> {
    if !root.exists() {
        return Err(RunnerError::Validation(format!(
            "validation root `{}` does not exist",
            root.display()
        )));
    }
    let is_std = root.file_name().and_then(|s| s.to_str()) == Some("std");
    let lock_name = if is_std { "lock.json" } else { "plumb.lock" };
    let mut verified = load_and_verify_lockfile(root, lock_name)?;

    let library = if is_std {
        verify_embedded_std_parity(&verified)?;
        verified.modules.clone()
    } else {
        let embedded = embedded_std()?;
        verified.store.extend_from(&embedded.store);
        verified.parses.extend_from(&embedded.parses);
        let mut std_pending = std::collections::BTreeSet::new();
        for pin in verified.lockfile.modules.values() {
            for imp in &pin.imports {
                if plumb_stdlib::is_std_module(imp) {
                    std_pending.insert(imp.clone());
                }
            }
        }
        for source in verified.modules.values() {
            let parsed = verified.parses.get(source);
            for item in &parsed.module.items {
                if let ItemKind::Audit { scope, .. } = &item.kind {
                    let scope_name = scope.dotted();
                    for (name, std_file) in &embedded.modules {
                        let std_mod = verified.parses.get(std_file);
                        if std_mod.module.items.iter().any(|i| {
                            matches!(&i.kind, ItemKind::Scope { name, .. } if name.dotted() == scope_name)
                        }) {
                            std_pending.insert(name.clone());
                        }
                    }
                }
            }
        }
        let mut needed_std = std::collections::BTreeSet::new();
        while let Some(name) = std_pending.pop_first() {
            if !needed_std.insert(name.clone()) {
                continue;
            }
            if let Some(pin) = embedded.lock.modules.get(&name) {
                for imp in &pin.imports {
                    if plumb_stdlib::is_std_module(imp) {
                        std_pending.insert(imp.clone());
                    }
                }
            }
        }
        if !needed_std.is_empty() {
            let data_config =
                DataConfig::for_modules(offline, verified.modules.keys().map(String::as_str))?;
            embedded.load_artifacts_for_modules(
                &needed_std,
                &mut verified.store,
                &data_config,
                "plumb data fetch --all",
                true,
            )?;
        }
        let mut library = embedded.modules.clone();
        library.extend(verified.modules.clone());
        library
    };

    let disk = memo::DiskMemo::open(root, cache);
    let evaluate = |(mod_name, source): (&String, &SourceFile),
                    parses: &mut plumb_check::ParseCache|
     -> Result<usize, RunnerError> {
        let warm = memo::WarmMemo::disk(disk.as_ref());
        let session = warm.session();
        let mut entry = source.clone();

        let path = &verified.lockfile.modules[mod_name].path;
        entry.name = if is_std {
            format!("std/{path}")
        } else {
            path.clone()
        };
        // Parity with the embedded standard library makes this root the standard library.
        if is_std {
            entry = entry.verified_as(mod_name.clone());
        }
        let parsed = parses.get(&entry);
        let plans = experiments::plans(&parsed.module)?;
        if !plans.is_empty() && !is_std {
            let mut worker = modules::CheckCache::default();
            let mut count = 0;
            for plan in plans {
                let run = experiment_in(
                    &root.join(path),
                    NamedAudit::Entry(&plan.name),
                    RunOptions {
                        locked: true,
                        offline,
                        cache,
                        ..RunOptions::default()
                    },
                    &mut worker,
                    None,
                )?;
                if let Some((name, _)) =
                    run.report.expectations.iter().find(|(_, passed)| !**passed)
                {
                    return Err(RunnerError::Validation(format!(
                        "`{mod_name}`: declared expectation on `{name}` did not hold in audit `{}`",
                        plan.name
                    )));
                }
                if run.report.audit_summary.is_none() {
                    return Err(RunnerError::Validation(format!(
                        "`{mod_name}`: audit `{}` did not complete as declared",
                        plan.name
                    )));
                }
                count += run.report.findings.len();
            }
            return Ok(count);
        }
        let report = lean::check_program(
            &entry,
            &library,
            &verified.store,
            root,
            None,
            parses,
            &session,
        );
        warm.persist(&session);
        if report
            .diagnostics
            .iter()
            .any(|d| d.severity == Severity::Error)
        {
            let mut all_sources = vec![entry];
            all_sources.extend(library.values().cloned());
            let mut rendered = String::new();
            for d in &report.diagnostics {
                rendered.push_str(&render_diag(d, &all_sources));
            }
            return Err(RunnerError::Diagnostics {
                path: source.name.clone(),
                rendered,
                diagnostics: structure_diagnostics(&report.diagnostics, &all_sources),
            });
        }
        for (name, holds) in &report.expectations {
            if !holds {
                return Err(RunnerError::Validation(format!(
                    "`{mod_name}`: declared expectation on `{name}` did not hold"
                )));
            }
        }
        Ok(report.findings.len())
    };
    let entries: Vec<_> = verified.modules.iter().collect();
    let workers = entries
        .len()
        .min(std::thread::available_parallelism().map_or(1, usize::from))
        .max(1);
    let next = std::sync::atomic::AtomicUsize::new(0);
    let total_findings = std::thread::scope(|scope| {
        let jobs = (0..workers)
            .map(|_| {
                let mut parses = verified.parses.clone();
                let evaluate = &evaluate;
                let entries = &entries;
                let next = &next;
                scope.spawn(move || -> Result<usize, RunnerError> {
                    let mut count = 0;
                    loop {
                        let idx = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        let Some(&entry) = entries.get(idx) else {
                            break;
                        };
                        count += evaluate(entry, &mut parses)?;
                    }
                    Ok(count)
                })
            })
            .collect::<Vec<_>>();
        jobs.into_iter()
            .map(|job| job.join().expect("validation worker panicked"))
            .sum::<Result<usize, RunnerError>>()
    })?;

    Ok(ValidationSummary {
        root: root.display().to_string(),
        modules: verified.modules.len(),
        artifacts: verified.lockfile.artifacts.len(),
        findings: total_findings,
    })
}

#[doc(hidden)]
pub fn verify_embedded_std_parity(verified: &VerifiedLibrary) -> Result<(), RunnerError> {
    for &(name, path, text) in EMBEDDED_STD {
        let Some(disk) = verified.modules.get(name) else {
            return Err(RunnerError::Validation(format!(
                "embedded std module `{name}` is missing from on-disk `std/`"
            )));
        };
        if text.as_bytes() != disk.text.as_bytes()
            || path.strip_prefix("std/") != Some(&verified.lockfile.modules[name].path)
        {
            return Err(RunnerError::Validation(format!(
                "on-disk std module `{name}` differs from embedded `crates/plumb-stdlib/src/lib.rs`"
            )));
        }
    }
    for name in verified.modules.keys() {
        if !EMBEDDED_STD.iter().any(|(embedded, _, _)| embedded == name) {
            return Err(RunnerError::Validation(format!(
                "on-disk std module `{name}` is not registered in `crates/plumb-stdlib/src/lib.rs`"
            )));
        }
    }
    let embedded_lock = verify_embedded_std_lock()?;
    let disk_artifacts: BTreeMap<_, _> = verified
        .lockfile
        .artifacts
        .values()
        .map(|pin| (pin.path.as_str(), (pin.sha256.as_str(), pin.byte_length)))
        .collect();
    for (path, embedded_pin) in &embedded_lock.artifacts {
        let Some(&(sha256, byte_length)) = disk_artifacts.get(path.as_str()) else {
            return Err(RunnerError::Validation(format!(
                "embedded std artifact `{path}` is missing from on-disk `std/` lockfile"
            )));
        };
        if sha256 != embedded_pin.sha256 || byte_length != embedded_pin.byte_length {
            return Err(RunnerError::Validation(format!(
                "on-disk std artifact `{path}` differs from embedded `std/lock.json`"
            )));
        }
    }
    for path in disk_artifacts.keys() {
        if !embedded_lock.artifacts.contains_key(*path) {
            return Err(RunnerError::Validation(format!(
                "on-disk std artifact `{path}` is not registered in embedded `std/lock.json`"
            )));
        }
    }
    if verified.lock_bytes != EMBEDDED_STD_LOCK.as_bytes() {
        return Err(RunnerError::Validation(
            "on-disk std lock differs from embedded crates/plumb-stdlib/src/lib.rs".into(),
        ));
    }
    Ok(())
}

pub fn load_receipt(path: &Path) -> Result<Receipt, RunnerError> {
    let bytes = fs::read(path).map_err(|source| RunnerError::IoPath {
        path: path.display().to_string(),
        source,
    })?;
    let receipt: Receipt = parse_json_strict(&bytes, &path.display().to_string())?;
    // Serde also accepts positional arrays for structs and collapses repeated set
    // elements. Neither is the evidence whose typed serialization we hash.
    if serde_json::from_slice::<serde_json::Value>(&bytes)? != serde_json::to_value(&receipt)? {
        return Err(RunnerError::Validation(format!(
            "noncanonical receipt structure in `{}`",
            path.display()
        )));
    }
    for (section, actual, expected) in [
        ("receipt", &receipt.schema_version, "plumb.receipt/v1"),
        (
            "audit body",
            &receipt.body.schema_version,
            "plumb.audit_body/v1",
        ),
    ] {
        if actual != expected {
            return Err(RunnerError::Validation(format!(
                "`{}` has unsupported {section} schema_version `{actual}` (expected `{expected}`)",
                path.display()
            )));
        }
    }
    let envelope = &receipt.envelope;
    let audit = envelope.audit.as_ref();
    let build_sha = envelope
        .build_id
        .split_once(':')
        .filter(|(version, _)| *version == envelope.plumb_version)
        .map_or("", |(_, digest)| digest);
    let digests = [
        ("build_id", Some(build_sha)),
        ("compiler_sha256", Some(envelope.compiler_sha256.as_str())),
        ("std_lock_sha256", Some(envelope.std_lock_sha256.as_str())),
        ("inputs_sha256", Some(envelope.inputs_sha256.as_str())),
        ("ir_sha256", Some(envelope.ir_sha256.as_str())),
        (
            "workspace_lock_sha256",
            envelope.workspace_lock_sha256.as_deref(),
        ),
        (
            "witness_sha256",
            audit.and_then(|a| a.witness_sha256.as_deref()),
        ),
        ("fix_sha256", audit.and_then(|a| a.fix_sha256.as_deref())),
    ]
    .into_iter()
    .filter_map(|(field, digest)| Some((field, digest?)))
    .chain(
        envelope
            .certificate_memo_hits
            .iter()
            .map(|hit| ("certificate_memo_hits", hit.as_str())),
    )
    .chain(
        receipt
            .body
            .findings
            .values()
            .filter_map(|f| f.comparison_inputs.as_ref())
            .flat_map(|input| {
                [
                    ("rows_sha256", input.rows_sha256.as_str()),
                    ("data_sha256", input.data_sha256.as_str()),
                    ("uncertainty_sha256", input.uncertainty_sha256.as_str()),
                    ("conditions_sha256", input.conditions_sha256.as_str()),
                ]
            }),
    );
    for (field, digest) in digests {
        if digest.len() != 64
            || !digest
                .bytes()
                .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
        {
            return Err(RunnerError::Validation(format!(
                "invalid SHA-256 in receipt field `{field}` in `{}`",
                path.display()
            )));
        }
    }
    if crate::evidence::hash_audit_body(&receipt.body)? != envelope.body_sha256
        || envelope.ir_sha256 != receipt.body.ir_sha256
        || crate::evidence::attempt_digest(envelope)? != envelope.attempt_id
    {
        return Err(RunnerError::Validation(format!(
            "receipt digest mismatch in `{}`",
            path.display()
        )));
    }
    Ok(receipt)
}

pub fn run_compare(
    left_path: &Path,
    right_path: &Path,
) -> Result<Vec<ComparisonVerdict>, RunnerError> {
    let left = read_attempt(left_path)?;
    let right = read_attempt(right_path)?;
    Ok(compare_receipts(&left, &right))
}

fn read_attempt(path: &Path) -> Result<Receipt, RunnerError> {
    if path.is_dir() {
        load_receipt(&path.join("receipt.json"))
    } else {
        load_receipt(path)
    }
}

pub fn run_diff(old: &Path, new: &Path) -> Result<plumb_evaluate::diff::ReceiptDiff, RunnerError> {
    let old = read_attempt(old)?;
    let new = read_attempt(new)?;
    Ok(plumb_evaluate::diff::diff_receipts(&old, &new)?)
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ParityReport {
    pub schema_version: String,
    pub target: String,
    pub theory: String,
    pub scope: String,
    pub std_lock_sha256: String,
    pub inputs_sha256: String,
    pub log_likelihood_convention: String,
    pub points: Vec<ParityPointReport>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ParityPointReport {
    pub index: usize,
    pub parameters: BTreeMap<String, String>,
    pub ir_sha256: String,
    pub blocks: BTreeMap<String, ParityBlockReport>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ParityBlockReport {
    pub disposition: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub bridge_id: Option<String>,
    #[serde(
        default,
        deserialize_with = "parity_quantity",
        skip_serializing_if = "Option::is_none"
    )]
    pub chi2: Option<Measure>,
    #[serde(
        default,
        deserialize_with = "parity_bound",
        skip_serializing_if = "Option::is_none"
    )]
    pub chi2_hi: Option<String>,
    #[serde(
        default,
        deserialize_with = "parity_bound",
        skip_serializing_if = "Option::is_none"
    )]
    pub chi2_profiled_lo: Option<String>,
    #[serde(
        default,
        deserialize_with = "parity_bound",
        skip_serializing_if = "Option::is_none"
    )]
    pub chi2_no_sys_lo: Option<String>,
    #[serde(
        default,
        deserialize_with = "parity_bound",
        skip_serializing_if = "Option::is_none"
    )]
    pub chi2_with_sys_hi: Option<String>,
    #[serde(
        default,
        deserialize_with = "plumb_domain::measure::optional_interval",
        skip_serializing_if = "Option::is_none"
    )]
    pub chi2_cutoff: Option<IntervalBound>,
    #[serde(
        default,
        deserialize_with = "parity_quantity",
        skip_serializing_if = "Option::is_none"
    )]
    pub log_likelihood: Option<Measure>,
    #[serde(
        default,
        deserialize_with = "parity_bound",
        skip_serializing_if = "Option::is_none"
    )]
    pub log_likelihood_lo: Option<String>,
    #[serde(
        default,
        deserialize_with = "parity_quantity",
        skip_serializing_if = "Option::is_none"
    )]
    pub predicted: Option<Measure>,
    #[serde(
        default,
        deserialize_with = "parity_quantity",
        skip_serializing_if = "Option::is_none"
    )]
    pub residual: Option<Measure>,
    #[serde(
        default,
        deserialize_with = "parity_quantity",
        skip_serializing_if = "Option::is_none"
    )]
    pub excess: Option<Measure>,
    #[serde(
        default,
        deserialize_with = "parity_quantity",
        skip_serializing_if = "Option::is_none"
    )]
    pub limit: Option<Measure>,
    #[serde(
        default,
        deserialize_with = "parity_quantity",
        skip_serializing_if = "Option::is_none"
    )]
    pub confidence: Option<Measure>,
    #[serde(
        default,
        deserialize_with = "parity_quantity",
        skip_serializing_if = "Option::is_none"
    )]
    pub relative_prediction: Option<Measure>,
    #[serde(
        default,
        deserialize_with = "plumb_domain::measure::optional_interval",
        skip_serializing_if = "Option::is_none"
    )]
    pub interval: Option<IntervalBound>,
    #[serde(
        default,
        deserialize_with = "parity_bound",
        skip_serializing_if = "Option::is_none"
    )]
    pub interval_level: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub contour_unit: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub joint_blocks: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub joint_excluded: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub active_biases: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub assumptions: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
}

fn parity_quantity<'de, D: serde::Deserializer<'de>>(d: D) -> Result<Option<Measure>, D::Error> {
    let value = Measure::deserialize(d)?;
    if let Measure::Text(s) = &value
        && plumb_domain::measure::canonical_rational(s).is_none()
    {
        return Err(serde::de::Error::custom(
            "expected a canonical rational or interval",
        ));
    }
    Ok(Some(value))
}

fn parity_bound<'de, D: serde::Deserializer<'de>>(d: D) -> Result<Option<String>, D::Error> {
    let value = String::deserialize(d)?;
    if plumb_domain::measure::canonical_rational(&value).is_none() {
        return Err(serde::de::Error::custom(
            "expected a canonical rational bound",
        ));
    }
    Ok(Some(value))
}

fn parse_parity_points(
    bytes: &[u8],
    path_label: &str,
) -> Result<Vec<BTreeMap<String, String>>, RunnerError> {
    let first = bytes.iter().copied().find(|b| !b.is_ascii_whitespace());
    let point_list = match first {
        Some(b'{') => vec![parse_json_strict::<BTreeMap<String, String>>(
            bytes, path_label,
        )?],
        Some(b'[') => parse_json_strict::<Vec<BTreeMap<String, String>>>(bytes, path_label)?,
        _ => {
            let _: serde_json::Value = parse_json_strict(bytes, path_label)?;
            return Err(RunnerError::Validation(format!(
                "parity points in {path_label} must be a JSON object mapping parameter names to string expressions, or an array of such objects"
            )));
        }
    };
    if point_list.is_empty() {
        return Err(RunnerError::Validation(
            "parity points file must contain at least one parameter point".into(),
        ));
    }
    Ok(point_list)
}

fn neg_half(value: &str) -> Option<String> {
    let q = plumb_domain::measure::canonical_rational(value)?;
    let half = plumb_evaluate::num::q_rat(-1, 2);
    Some(plumb_evaluate::num::q_canonical(&(q * half)))
}

fn finding_to_parity_block(finding: &plumb_domain::Finding) -> ParityBlockReport {
    let text = |key| {
        finding
            .measures
            .get(key)
            .and_then(Measure::as_str)
            .map(str::to_owned)
    };
    let chi2 = finding.measures.get("chi2").cloned();
    let chi2_hi = text("chi2.hi");
    let log_likelihood = chi2.as_ref().and_then(|value| match value {
        Measure::Text(q) => neg_half(q).map(Measure::Text),
        Measure::Interval(bound) => Some(Measure::Interval(IntervalBound {
            lo: neg_half(&bound.hi)?,
            hi: neg_half(&bound.lo)?,
        })),
    });
    let log_likelihood_lo = chi2_hi.as_deref().and_then(neg_half);
    let detail = match &finding.disposition {
        plumb_domain::Disposition::Blocked { detail, .. } => Some(detail.clone()),
        plumb_domain::Disposition::Evaluated {
            outcome: plumb_domain::Outcome::Conflict { witness, .. },
        } => Some(witness.clone()),
        plumb_domain::Disposition::Evaluated {
            outcome: plumb_domain::Outcome::Unresolved { detail, .. },
        } => Some(detail.clone()),
        plumb_domain::Disposition::Evaluated {
            outcome:
                plumb_domain::Outcome::NonIdentifiable {
                    degeneracy_witness, ..
                },
        } => Some(degeneracy_witness.clone()),
        plumb_domain::Disposition::Evaluated {
            outcome: plumb_domain::Outcome::SystematicsLimited { detail, .. },
        } => Some(detail.clone()),
        _ => None,
    };
    ParityBlockReport {
        disposition: finding.disposition.class_key().to_string(),
        bridge_id: finding.bridge_id.clone(),
        chi2,
        chi2_hi,
        chi2_profiled_lo: text("chi2_profiled.lo"),
        chi2_no_sys_lo: text("chi2_no_sys.lo"),
        chi2_with_sys_hi: text("chi2_with_sys.hi"),
        chi2_cutoff: finding
            .measures
            .get("chi2.cutoff")
            .and_then(Measure::as_interval)
            .cloned(),
        log_likelihood,
        log_likelihood_lo,
        predicted: finding.measures.get("predicted").cloned(),
        residual: finding.measures.get("residual").cloned(),
        excess: finding.measures.get("excess").cloned(),
        limit: finding.measures.get("limit").cloned(),
        confidence: finding.measures.get("confidence").cloned(),
        relative_prediction: finding.measures.get("relative_prediction").cloned(),
        interval: finding
            .measures
            .get("interval")
            .and_then(Measure::as_interval)
            .cloned(),
        interval_level: text("interval.level"),
        contour_unit: text("contour.unit"),
        joint_blocks: text("joint.blocks"),
        joint_excluded: text("joint.excluded"),
        active_biases: finding.active_biases.clone(),
        assumptions: finding.assumptions.assumptions.keys().cloned().collect(),
        detail,
    }
}

pub fn run_parity(
    target: &Path,
    std_root: Option<&Path>,
    theory: &str,
    scope: &str,
    points_path: &Path,
) -> Result<ParityReport, RunnerError> {
    run_parity_with_cache(target, std_root, theory, scope, points_path, true)
}
pub fn run_parity_with_cache(
    target: &Path,
    std_root: Option<&Path>,
    theory: &str,
    scope: &str,
    points_path: &Path,
    cache: bool,
) -> Result<ParityReport, RunnerError> {
    run_parity_with_lock_mode(target, std_root, theory, scope, points_path, cache, false)
}

#[allow(clippy::too_many_arguments)]
pub fn run_parity_with_lock_mode(
    target: &Path,
    std_root: Option<&Path>,
    theory: &str,
    scope: &str,
    points_path: &Path,
    cache: bool,
    locked: bool,
) -> Result<ParityReport, RunnerError> {
    run_parity_with_options(
        target,
        std_root,
        theory,
        scope,
        points_path,
        cache,
        locked,
        false,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn run_parity_with_options(
    target: &Path,
    std_root: Option<&Path>,
    theory: &str,
    scope: &str,
    points_path: &Path,
    cache: bool,
    locked: bool,
    offline: bool,
) -> Result<ParityReport, RunnerError> {
    prepare_embedded_std(target, cache)?;
    let mut loaded =
        load_audit_program_in(target, std_root, Some(scope), None, locked, offline, None)?;
    let disk = memo::DiskMemo::open(&loaded.workspace_root, cache);
    let warm = memo::WarmMemo::disk(disk.as_ref());
    let memo = warm.session();
    let points_bytes = fs::read(points_path).map_err(|source| RunnerError::IoPath {
        path: points_path.display().to_string(),
        source,
    })?;
    let point_list = parse_parity_points(&points_bytes, &points_path.display().to_string())?;
    let inputs = (
        &loaded.inputs_sha256,
        theory,
        scope,
        crate::evidence::sha256_hex(&points_bytes),
    );
    let inputs_sha256 = crate::evidence::sha256_hex(&serde_json::to_vec(&inputs)?);

    crate::loader::warm_std_parses(&loaded.modules);
    let parsed = plumb_check::ParsedProgram::read(
        std::slice::from_ref(&loaded.entry_file),
        &loaded.modules,
        Some(scope),
        &mut loaded.parses,
    )
    .map_err(|d| preparation_error(target, &loaded, None, d))?;
    let mut points = Vec::with_capacity(point_list.len());
    let mut session = plumb_check::ParitySession::new(theory, scope);
    for (index, parameters) in point_list.into_iter().enumerate() {
        let audit = plumb_check::audit::Audit {
            theory,
            scope,
            witness: Some(&parameters),
            fixed: None,
            mode: AuditMode::Parity,
        };
        let point = session
            .prepare_point(&parsed, &loaded.store, &parameters)
            .map_err(|d| preparation_error(target, &loaded, Some(&audit), d))?;
        let report = lean::check_prepared(
            point,
            &loaded.store,
            &loaded.workspace_root,
            Some(&audit),
            &memo,
            &ReplaySession::default(),
        );
        warm.persist(&memo);
        let blocks = report
            .findings
            .iter()
            .map(|(id, f)| (id.clone(), finding_to_parity_block(f)))
            .collect();
        points.push(ParityPointReport {
            index,
            parameters,
            ir_sha256: report.ir_sha256,
            blocks,
        });
    }
    Ok(ParityReport {
        schema_version: "plumb.parity/v1".to_string(),
        target: target.display().to_string(),
        theory: theory.to_string(),
        scope: scope.to_string(),
        std_lock_sha256: loaded.std_lock_sha256,
        inputs_sha256,
        log_likelihood_convention: "-0.5 * chi2 (Gaussian, excluding normalization constant)"
            .to_string(),
        points,
    })
}
