use crate::check::audit::AuditMode;
mod camb;
mod class;
pub mod doc;
pub mod lean;
mod memo;

use crate::check::{ArtifactStore, Report};
use crate::domain::json::{StrictJsonError, parse_json_strict};
use crate::domain::{ComparisonVerdict, ExecutionState, Receipt};
use crate::evaluate::compare_receipts;
use crate::evidence::{EvidenceError, ReceiptMetadata, build_receipt, write_receipt_atomic};
use crate::loader::{
    LoadedProgram, LoaderError, Lockfile, VerifiedLibrary, check_lockfile_up_to_date, embedded_std,
    find_workspace_root_for_file, load_and_verify_lockfile, load_audit_program,
    load_program_with_lock_mode, write_lockfile_atomic,
};
use crate::report::render_markdown;
use crate::stdlib::{EMBEDDED_STD, EMBEDDED_STD_ARTIFACTS, EMBEDDED_STD_LOCK};
use crate::syntax::ast::ItemKind;
use crate::syntax::diag::{Diagnostic, Severity, render as render_diag};
use crate::syntax::span::SourceFile;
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
    #[serde(skip)]
    pub sources: Vec<SourceFile>,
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

pub fn run_check(target: &Path, out_dir: Option<&Path>) -> Result<CheckRun, RunnerError> {
    run_check_with_std(target, default_std_root().as_deref(), out_dir)
}

pub fn run_check_with_std(
    target: &Path,
    std_root: Option<&Path>,
    out_dir: Option<&Path>,
) -> Result<CheckRun, RunnerError> {
    run_check_with_parent(target, std_root, out_dir, None)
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
    pub parent: Option<&'a Path>,
    pub cache: bool,
    pub boltzmann: Option<BoltzmannPin<'a>>,
    pub fix: Option<&'a Path>,
}

#[derive(Clone, Copy, Default)]
pub struct RunPolicy {
    pub locked: bool,
    pub force: bool,
}

pub struct AuditSelection<'a> {
    pub theory: Option<&'a str>,
    pub scope: Option<&'a str>,
    pub witness: Option<&'a Path>,
}

pub fn run_check_with_parent(
    target: &Path,
    std_root: Option<&Path>,
    out_dir: Option<&Path>,
    parent: Option<&Path>,
) -> Result<CheckRun, RunnerError> {
    run_check_with_options(
        target,
        std_root,
        out_dir,
        RunOptions {
            parent,
            cache: true,
            boltzmann: None,
            fix: None,
        },
    )
}
pub fn run_check_with_options(
    target: &Path,
    std_root: Option<&Path>,
    out_dir: Option<&Path>,
    options: RunOptions,
) -> Result<CheckRun, RunnerError> {
    run_check_with_policy(target, std_root, out_dir, options, RunPolicy::default())
}

pub fn run_check_with_policy(
    target: &Path,
    std_root: Option<&Path>,
    out_dir: Option<&Path>,
    options: RunOptions,
    policy: RunPolicy,
) -> Result<CheckRun, RunnerError> {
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
    let mut loaded = load_program_with_lock_mode(target, None, std_root, policy.locked)?;
    let disk = memo::DiskMemo::open(&loaded.workspace_root, options.cache);
    let session = memo::session(disk.as_ref());
    let report = lean::check_program(
        &loaded.entry_file,
        &loaded.modules,
        &loaded.store,
        &loaded.workspace_root,
        None,
        &mut loaded.parses,
        &session,
    );
    let (hits, keys) = memo::persist(disk.as_ref(), &session);
    if report.scope_id.is_some()
        && let Some(disk) = disk.as_ref()
    {
        disk.record_pack(
            &loaded.std_lock_sha256,
            &loaded.inputs_sha256,
            &report.ir_sha256,
            &keys,
        );
    }
    finish_run(
        target,
        out_dir,
        loaded,
        report,
        predecessor,
        hits,
        policy.force,
    )
}

pub fn run_audit(
    target: &Path,
    std_root: Option<&Path>,
    out_dir: Option<&Path>,
    theory: &str,
    scope: &str,
    witness_path: Option<&Path>,
) -> Result<CheckRun, RunnerError> {
    run_audit_with_parent(target, std_root, out_dir, theory, scope, witness_path, None)
}

pub fn run_audit_with_parent(
    target: &Path,
    std_root: Option<&Path>,
    out_dir: Option<&Path>,
    theory: &str,
    scope: &str,
    witness_path: Option<&Path>,
    parent: Option<&Path>,
) -> Result<CheckRun, RunnerError> {
    run_audit_with_options(
        target,
        std_root,
        out_dir,
        theory,
        scope,
        witness_path,
        RunOptions {
            parent,
            cache: true,
            boltzmann: None,
            fix: None,
        },
    )
}
pub fn run_audit_with_options(
    target: &Path,
    std_root: Option<&Path>,
    out_dir: Option<&Path>,
    theory: &str,
    scope: &str,
    witness_path: Option<&Path>,
    options: RunOptions,
) -> Result<CheckRun, RunnerError> {
    run_audit_with_policy(
        target,
        std_root,
        out_dir,
        AuditSelection {
            theory: Some(theory),
            scope: Some(scope),
            witness: witness_path,
        },
        options,
        RunPolicy::default(),
    )
}

pub fn run_audit_with_policy(
    target: &Path,
    std_root: Option<&Path>,
    out_dir: Option<&Path>,
    selection: AuditSelection<'_>,
    options: RunOptions,
    policy: RunPolicy,
) -> Result<CheckRun, RunnerError> {
    let predecessor = load_parent(options.parent)?;
    let mut loaded = load_audit_program(target, std_root, selection.scope, policy.locked)?;
    let entry = loaded.parses.get(&loaded.entry_file);
    let (theory, scope) = select_audit(target, &loaded.entry_file, &entry, &selection)?;
    let scope = scope.as_ref();
    let witness_bytes = selection
        .witness
        .map(|path| {
            fs::read(path).map_err(|source| RunnerError::IoPath {
                path: path.display().to_string(),
                source,
            })
        })
        .transpose()?;
    let witness = witness_bytes
        .as_deref()
        .map(|bytes| parse_json_strict::<BTreeMap<String, String>>(bytes, "witness"))
        .transpose()?;
    let fix_bytes = options
        .fix
        .map(|path| {
            fs::read(path).map_err(|source| RunnerError::IoPath {
                path: path.display().to_string(),
                source,
            })
        })
        .transpose()?;
    let fixed = fix_bytes
        .as_deref()
        .map(|bytes| parse_json_strict::<BTreeMap<String, String>>(bytes, "fix"))
        .transpose()?;
    let witness_sha = witness_bytes.as_deref().map(crate::evidence::sha256_hex);
    let fix_sha = fix_bytes.as_deref().map(crate::evidence::sha256_hex);
    loaded.inputs_sha256 = if let Some(fix_sha) = fix_sha {
        let inputs = (&loaded.inputs_sha256, theory, scope, witness_sha, fix_sha);
        crate::evidence::sha256_hex(&serde_json::to_vec(&inputs)?)
    } else {
        let inputs = (&loaded.inputs_sha256, theory, scope, witness_sha);
        crate::evidence::sha256_hex(&serde_json::to_vec(&inputs)?)
    };
    let audit = crate::check::audit::Audit {
        theory,
        scope,
        witness: witness.as_ref(),
        fixed: fixed.as_ref(),
        mode: AuditMode::Search,
    };
    let disk = memo::DiskMemo::open(&loaded.workspace_root, options.cache);
    let session = memo::session(disk.as_ref());
    let report = if let Some(pin) = options.boltzmann {
        if policy.locked {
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
        if witness.is_some() || fixed.is_some() {
            return Err(RunnerError::Validation(
                "a backend point uses only the singleton parameters declared by its theory".into(),
            ));
        }
        class::audit(&mut loaded, theory, scope, pin, disk.as_ref(), &session)?
    } else {
        lean::check_program(
            &loaded.entry_file,
            &loaded.modules,
            &loaded.store,
            &loaded.workspace_root,
            Some(&audit),
            &mut loaded.parses,
            &session,
        )
    };
    let (hits, keys) = memo::persist(disk.as_ref(), &session);
    if report.scope_id.is_some()
        && let Some(disk) = disk.as_ref()
    {
        disk.record_pack(
            &loaded.std_lock_sha256,
            &loaded.inputs_sha256,
            &report.ir_sha256,
            &keys,
        );
    }
    finish_run(
        target,
        out_dir,
        loaded,
        report,
        predecessor,
        hits,
        policy.force,
    )
}

fn select_audit<'a>(
    target: &Path,
    source: &SourceFile,
    entry: &'a crate::syntax::parser::Parse,
    selection: &AuditSelection<'a>,
) -> Result<(&'a str, std::borrow::Cow<'a, str>), RunnerError> {
    if entry
        .diagnostics
        .iter()
        .any(|d| d.severity == Severity::Error)
    {
        let sources = std::slice::from_ref(source);
        return Err(RunnerError::Diagnostics {
            path: target.display().to_string(),
            rendered: entry
                .diagnostics
                .iter()
                .map(|d| render_diag(d, sources))
                .collect(),
            diagnostics: structure_diagnostics(&entry.diagnostics, sources),
        });
    }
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

fn finish_run(
    target: &Path,
    out_dir: Option<&Path>,
    loaded: LoadedProgram,
    report: Report,
    predecessor: Option<ParentReceipt>,
    hits: Vec<String>,
    force: bool,
) -> Result<CheckRun, RunnerError> {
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
            .any(|d| d.code == crate::syntax::diag::Code::InvalidDataArtifact)
        {
            for (id, f) in &report.findings {
                if let crate::domain::Disposition::Blocked {
                    reason: crate::domain::RefusalReason::MissingAsset,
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
        sources: all_sources,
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

pub fn lock_dir(root: &Path) -> Result<(PathBuf, Lockfile), RunnerError> {
    let (dir, lock_name, prefix) = resolve_lock_target(root)?;
    let lock = write_lockfile_atomic(&dir, lock_name, prefix)?;
    Ok((dir.join(lock_name), lock))
}

pub fn check_lock_dir(root: &Path) -> Result<(PathBuf, Lockfile), RunnerError> {
    let (dir, lock_name, prefix) = resolve_lock_target(root)?;
    let lock = check_lockfile_up_to_date(&dir, lock_name, prefix)?;
    Ok((dir.join(lock_name), lock))
}

pub fn validate_dir(root: &Path) -> Result<ValidationSummary, RunnerError> {
    validate_dir_with_cache(root, true)
}

pub fn validate_dir_with_cache(root: &Path, cache: bool) -> Result<ValidationSummary, RunnerError> {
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
        let mut library = embedded.modules.clone();
        library.extend(verified.modules.clone());
        library
    };

    let disk = memo::DiskMemo::open(root, cache);
    let evaluate = |(mod_name, source): (&String, &SourceFile),
                    parses: &mut crate::check::ParseCache|
     -> Result<usize, RunnerError> {
        let session = memo::session(disk.as_ref());
        let mut entry = source.clone();

        let path = &verified.lockfile.modules[mod_name].path;
        entry.name = if is_std {
            format!("std/{path}")
        } else {
            path.clone()
        };
        let report = lean::check_program(
            &entry,
            &library,
            &verified.store,
            root,
            None,
            parses,
            &session,
        );
        memo::persist(disk.as_ref(), &session);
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

fn verify_embedded_std_parity(verified: &VerifiedLibrary) -> Result<(), RunnerError> {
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
                "on-disk std module `{name}` differs from embedded `src/stdlib.rs`"
            )));
        }
    }
    for name in verified.modules.keys() {
        if !EMBEDDED_STD.iter().any(|(embedded, _, _)| embedded == name) {
            return Err(RunnerError::Validation(format!(
                "on-disk std module `{name}` is not registered in `src/stdlib.rs`"
            )));
        }
    }
    let disk_artifacts: BTreeMap<_, _> = verified
        .lockfile
        .artifacts
        .values()
        .map(|pin| (pin.path.as_str(), pin.sha256.as_str()))
        .collect();
    for &(path, text) in EMBEDDED_STD_ARTIFACTS {
        let Some(sha256) = disk_artifacts.get(path) else {
            return Err(RunnerError::Validation(format!(
                "embedded std artifact `{path}` is missing from on-disk `std/` lockfile"
            )));
        };
        if verified.store.bytes(sha256) != Some(text.as_bytes()) {
            return Err(RunnerError::Validation(format!(
                "on-disk std artifact `{path}` differs from embedded `src/stdlib.rs`"
            )));
        }
    }
    for path in disk_artifacts.keys() {
        if !EMBEDDED_STD_ARTIFACTS
            .iter()
            .any(|(embedded, _)| embedded == path)
        {
            return Err(RunnerError::Validation(format!(
                "on-disk std artifact `{path}` is not registered in `src/stdlib.rs`"
            )));
        }
    }
    if verified.lock_bytes != EMBEDDED_STD_LOCK.as_bytes() {
        return Err(RunnerError::Validation(
            "on-disk std lock differs from embedded src/stdlib.rs".into(),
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
    let digests = [
        ("std_lock_sha256", &envelope.std_lock_sha256),
        ("inputs_sha256", &envelope.inputs_sha256),
        ("ir_sha256", &envelope.ir_sha256),
    ]
    .into_iter()
    .chain(
        envelope
            .certificate_memo_hits
            .iter()
            .map(|hit| ("certificate_memo_hits", hit)),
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
        || crate::evidence::attempt_digest(
            &envelope.body_sha256,
            &envelope.inputs_sha256,
            &envelope.std_lock_sha256,
            envelope.predecessor_attempt_id.as_deref(),
            &envelope.execution,
            &envelope.target,
            &envelope.plumb_version,
        )? != envelope.attempt_id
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
    let left = load_receipt(left_path)?;
    let right = load_receipt(right_path)?;
    Ok(compare_receipts(&left, &right))
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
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
pub struct ParityPointReport {
    pub index: usize,
    pub parameters: BTreeMap<String, String>,
    pub ir_sha256: String,
    pub blocks: BTreeMap<String, ParityBlockReport>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParityBlockReport {
    pub disposition: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub bridge_id: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub chi2: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub chi2_lo: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub chi2_hi: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub log_likelihood: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub log_likelihood_lo: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub log_likelihood_hi: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub predicted: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub residual: Option<String>,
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
    let q = crate::evaluate::num::q_from_str(value)?;
    let half = crate::evaluate::num::q_rat(-1, 2);
    Some(crate::evaluate::num::q_canonical(&(q * half)))
}

fn finding_to_parity_block(finding: &crate::domain::Finding) -> ParityBlockReport {
    let chi2 = finding.measures.get("chi2").cloned();
    let chi2_lo = finding.measures.get("chi2.lo").cloned();
    let chi2_hi = finding.measures.get("chi2.hi").cloned();
    let log_likelihood = chi2.as_deref().and_then(neg_half);
    let log_likelihood_lo = chi2_hi.as_deref().and_then(neg_half);
    let log_likelihood_hi = chi2_lo.as_deref().and_then(neg_half);
    let detail = match &finding.disposition {
        crate::domain::Disposition::Blocked { detail, .. } => Some(detail.clone()),
        crate::domain::Disposition::Evaluated {
            outcome: crate::domain::Outcome::Conflict { witness, .. },
        } => Some(witness.clone()),
        crate::domain::Disposition::Evaluated {
            outcome: crate::domain::Outcome::Unresolved { detail, .. },
        } => Some(detail.clone()),
        crate::domain::Disposition::Evaluated {
            outcome:
                crate::domain::Outcome::NonIdentifiable {
                    degeneracy_witness, ..
                },
        } => Some(degeneracy_witness.clone()),
        crate::domain::Disposition::Evaluated {
            outcome: crate::domain::Outcome::SystematicsLimited { enclosure, .. },
        } => Some(enclosure.clone()),
        _ => None,
    };
    ParityBlockReport {
        disposition: finding.disposition.class_key().to_string(),
        bridge_id: finding.bridge_id.clone(),
        chi2,
        chi2_lo,
        chi2_hi,
        log_likelihood,
        log_likelihood_lo,
        log_likelihood_hi,
        predicted: finding.measures.get("predicted").cloned(),
        residual: finding.measures.get("residual").cloned(),
        joint_blocks: finding.measures.get("joint.blocks").cloned(),
        joint_excluded: finding.measures.get("joint.excluded").cloned(),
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

pub fn run_parity_with_lock_mode(
    target: &Path,
    std_root: Option<&Path>,
    theory: &str,
    scope: &str,
    points_path: &Path,
    cache: bool,
    locked: bool,
) -> Result<ParityReport, RunnerError> {
    let mut loaded = load_audit_program(target, std_root, Some(scope), locked)?;
    let disk = memo::DiskMemo::open(&loaded.workspace_root, cache);
    let memo = memo::session(disk.as_ref());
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

    let diagnostics_error = |diagnostics: Vec<crate::syntax::diag::Diagnostic>| {
        let mut all_sources = vec![loaded.entry_file.clone()];
        all_sources.extend(loaded.modules.values().cloned());
        let mut rendered = String::new();
        for d in &diagnostics {
            rendered.push_str(&render_diag(d, &all_sources));
        }
        RunnerError::Diagnostics {
            path: target.display().to_string(),
            rendered,
            diagnostics: structure_diagnostics(&diagnostics, &all_sources),
        }
    };
    let parsed = crate::check::ParsedProgram::read(
        std::slice::from_ref(&loaded.entry_file),
        &loaded.modules,
        true,
        &mut loaded.parses,
    )
    .map_err(diagnostics_error)?;
    let mut points = Vec::with_capacity(point_list.len());
    let mut session = crate::check::ParitySession::new(theory, scope);
    for (index, parameters) in point_list.into_iter().enumerate() {
        let audit = crate::check::audit::Audit {
            theory,
            scope,
            witness: Some(&parameters),
            fixed: None,
            mode: AuditMode::Parity,
        };
        let point = session
            .prepare_point(&parsed, &loaded.store, &parameters)
            .map_err(diagnostics_error)?;
        let report = lean::check_prepared(
            point,
            &loaded.store,
            &loaded.workspace_root,
            parsed.entry_name().unwrap_or(""),
            Some(&audit),
            &memo,
        );
        let (_, keys) = memo::persist(disk.as_ref(), &memo);
        if let Some(disk) = &disk {
            disk.record_pack(
                &loaded.std_lock_sha256,
                &inputs_sha256,
                &report.ir_sha256,
                &keys,
            );
        }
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::{Disposition, RefusalReason};
    use crate::evidence::sha256_hex;
    use crate::loader::LockedArtifact;
    use tempfile::tempdir;

    const DESI_TABLE: &str = "data/desi_dr2_bao.table.json";

    fn write_embedded_std(root: &Path) {
        let files = EMBEDDED_STD
            .iter()
            .map(|(_, path, text)| (path.strip_prefix("std/").unwrap(), *text))
            .chain(EMBEDDED_STD_ARTIFACTS.iter().copied());
        for (path, text) in files {
            let path = root.join(path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, text).unwrap();
        }
        fs::write(root.join("lock.json"), EMBEDDED_STD_LOCK).unwrap();
    }

    fn write_ladder_entry(root: &Path) -> PathBuf {
        let path = root.join("ladder.plumb");
        fs::write(
            &path,
            include_str!("../../examples/cosmology/hubble_tension.plumb"),
        )
        .unwrap();
        path
    }

    #[test]
    fn standalone_check_loads_embedded_std_modules_and_artifacts() {
        let dir = tempdir().unwrap();
        let entry = write_ladder_entry(dir.path());
        let run = run_check_with_std(&entry, None, None).unwrap();
        assert!(run.report.diagnostics.is_empty());
        for (name, class) in [
            ("planck_vs_shoes_h0", "conflict"),
            ("desi_shoes_rd_honest", "compared"),
        ] {
            assert_eq!(run.report.findings[name].disposition.class_key(), class);
            assert_eq!(run.report.expectations.get(name), Some(&true));
        }
    }

    #[test]
    fn embedded_and_explicit_std_share_a_receipt_identity_until_relocked() {
        use crate::domain::ComparisonVerdict;
        let dir = tempdir().unwrap();
        let disk = dir.path().join("std");
        write_embedded_std(&disk);
        let entry = dir.path().join("case.plumb");
        let source = "role test.a: Dimensionless\nmeasurement obs: test.a = 0 +- 1\ntheory model { predict test.a = 0 }\ncompare trial: obs ~ model\n  accept chi2 <= 4\n  by gaussian_ldlt\n";
        fs::write(&entry, source).unwrap();
        let check = |std| run_check_with_std(&entry, std, None).unwrap().receipt;
        let embedded = check(None);
        let explicit = check(Some(&disk));
        assert_eq!(
            embedded.envelope.std_lock_sha256,
            sha256_hex(&fs::read(disk.join("lock.json")).unwrap())
        );
        assert!(matches!(
            compare_receipts(&embedded, &explicit).as_slice(),
            [ComparisonVerdict::Comparable {
                same_body_digest: true,
                ..
            }]
        ));
        fs::write(
            &entry,
            source.replace("predict test.a = 0", "predict test.a = 1"),
        )
        .unwrap();
        assert!(
            matches!(compare_receipts(&embedded, &check(Some(&disk))).as_slice(), [ComparisonVerdict::Comparable { same_body_digest: false, left_value, right_value, .. }] if left_value != right_value)
        );
        let core = disk.join("core.plumb");
        fs::write(&core, format!("{}\n", fs::read_to_string(&core).unwrap())).unwrap();
        lock_dir(&disk).unwrap();
        assert!(matches!(
            compare_receipts(&embedded, &check(Some(&disk))).as_slice(),
            [ComparisonVerdict::Refused {
                reason: RefusalReason::IncompatibleConditioning,
                ..
            }]
        ));
    }

    fn assert_shared_lineage_refused(source: &str, origin: &str) {
        let dir = tempdir().unwrap();
        let entry = dir.path().join("joint.plumb");
        fs::write(&entry, source).unwrap();
        let run = run_check_with_std(&entry, None, None).unwrap();
        assert!(
            run.report.diagnostics.is_empty(),
            "{:?}",
            run.report.diagnostics
        );
        let finding = &run.report.findings["joint_marginals"];
        assert!(
            matches!(
                &finding.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::UnknownDatasetDependence,
                    detail,
                    ..
                } if detail.contains(origin)
            ),
            "{finding:?}"
        );
    }

    #[test]
    fn planck_h0_and_rd_cannot_be_combined_as_independent_marginals() {
        assert_shared_lineage_refused(
            r#"
import std.cosmology.cmb.planck_2018
theory planck_pair {
  assume ontology.cold_dark_matter, regime.flat_lcdm_background, ontology.standard_neutrinos_neff3046, ontology.standard_bbn_recombination, ontology.planck_base_gravity
  predict cosmo.hubble_constant = 67.36 km/s/Mpc
  predict cosmo.drag_horizon = 147.09 Mpc
}

compare joint_marginals : planck_2018_h0, planck_2018_rd ~ planck_pair
  accept chi2 <= 9
  by consistency_graph
"#,
            "planck_2018_base_lcdm_posterior",
        );
    }

    #[test]
    fn planck_free_neff_and_fixed_neff_ruler_share_cmb_data_across_fits() {
        assert_shared_lineage_refused(
            r#"
import std.cosmology.cmb.planck_2018

theory standard_radiation {
  assume ontology.cold_dark_matter, ontology.standard_neutrinos_neff3046,
         ontology.standard_bbn_recombination, regime.flat_lcdm_background, regime.planck_free_neff,
         ontology.planck_base_gravity
  predict particle.delta_neff = 0
  predict cosmo.drag_horizon = 145 Mpc
}
compare joint_marginals : planck_2018_delta_neff, planck_2018_rd ~ standard_radiation
  accept chi2 <= 9
  by consistency_graph
"#,
            "planck_2018_cmb_likelihood",
        );
    }

    #[test]
    fn shoes_mb0_and_ab_cannot_be_combined_as_independent_marginals() {
        assert_shared_lineage_refused(
            r#"
import std.astronomy.supernovae.shoes_2022

theory shoes_marginal_model {
  M_B : mag
  a_B : Dimensionless
  assume calibration.shoes_2022_baseline, calibration.sn_standardization, regime.low_z_cosmography
  predict astro.sn_ia_fiducial_mB = M_B
  predict astro.hubble_intercept = a_B
}

compare joint_marginals : shoes_2022_mb0, shoes_hubble_flow_aB ~ shoes_marginal_model
  at M_B = -19.253 mag, a_B = 0.714158
  accept chi2 <= 9
  by consistency_graph
"#,
            "lmc_deb",
        );
    }

    #[test]
    fn workspace_artifact_pin_cannot_shadow_the_std_desi_table() {
        let workspace = tempdir().unwrap();
        let root = workspace.path();
        let entry = write_ladder_entry(root);
        let disk_std = Path::new(env!("CARGO_MANIFEST_DIR")).join("std");
        let baseline = run_check_with_std(&entry, Some(&disk_std), None).unwrap();
        assert_eq!(
            baseline.report.findings["desi_shoes_rd_honest"]
                .disposition
                .class_key(),
            "compared"
        );
        let bytes = b"{\"rows\":[]}";
        fs::create_dir(root.join("data")).unwrap();
        fs::write(root.join(DESI_TABLE), bytes).unwrap();
        let (lock_path, mut lock) = lock_dir(root).unwrap();
        let workspace_hash = sha256_hex(bytes);
        lock.artifacts.insert(
            DESI_TABLE.to_string(),
            LockedArtifact {
                path: DESI_TABLE.to_string(),
                sha256: workspace_hash.clone(),
                byte_length: bytes.len() as u64,
            },
        );
        fs::write(lock_path, serde_json::to_vec(&lock).unwrap()).unwrap();

        let loaded = load_program_with_lock_mode(&entry, None, Some(&disk_std), true).unwrap();
        assert_eq!(
            loaded.store.sha256_for_path(DESI_TABLE),
            Some(workspace_hash.as_str())
        );
        for std_root in [Some(disk_std.as_path()), None] {
            let run = locked_check(&entry, std_root).unwrap();
            assert_eq!(run.report, baseline.report);
        }
        validate_dir(root).unwrap();
    }

    #[test]
    fn validate_refuses_relocked_std_artifact_that_differs_from_embedded_bytes() {
        let dir = tempdir().unwrap();
        let root = dir.path().join("std");
        write_embedded_std(&root);
        verify_embedded_std_parity(&load_and_verify_lockfile(&root, "lock.json").unwrap()).unwrap();

        fs::write(root.join("lock.json"), format!("{EMBEDDED_STD_LOCK} ")).unwrap();
        assert!(
            matches!(validate_dir(&root), Err(RunnerError::Validation(s)) if s.contains("on-disk std lock differs"))
        );
        let path = root.join(DESI_TABLE);
        let mut bytes = fs::read(&path).unwrap();
        bytes.push(b' ');
        fs::write(&path, bytes).unwrap();
        lock_dir(&root).unwrap();
        check_lock_dir(&root).unwrap();
        assert!(matches!(
            validate_dir(&root),
            Err(RunnerError::Validation(detail))
                if detail.contains(DESI_TABLE) && detail.contains("differs from embedded")
        ));
    }

    #[test]
    fn workspace_cannot_supply_std_core() {
        let dir = tempdir().unwrap();
        let root = dir.path();
        let path = root.join("core.plumb");
        fs::write(&path, "convention c : m/s = 1 m/s\n").unwrap();
        let (lock_path, mut lock) = lock_dir(root).unwrap();
        fs::create_dir(root.join("std")).unwrap();
        let fake_core = root.join("std/core.plumb");
        fs::rename(path, &fake_core).unwrap();
        fs::remove_file(&lock_path).unwrap();
        assert!(matches!(
            run_check_with_std(&fake_core, None, None),
            Err(RunnerError::Loader(LoaderError::ReservedStdModule(_)))
        ));

        let mut pin = lock.modules.remove("core").unwrap();
        pin.path = "std/core.plumb".to_string();
        for name in ["std.core", "core"] {
            lock.modules.insert(name.to_string(), pin.clone());
            fs::write(&lock_path, serde_json::to_vec(&lock).unwrap()).unwrap();
            assert!(matches!(
                validate_dir(root),
                Err(RunnerError::Loader(LoaderError::ReservedStdModule(_)))
            ));
            lock.modules.remove(name);
        }
    }

    #[test]
    fn workspace_under_a_std_parent_keeps_its_own_artifact_namespace() {
        let dir = tempdir().unwrap();
        let root = dir.path().join("std/project");
        fs::create_dir_all(&root).unwrap();
        let entry = root.join("main.plumb");
        fs::write(&entry, "artifact a : Axes from \"axes.dat\" rows 0\n").unwrap();
        fs::write(
            root.join("axes.dat"),
            br#"{"schema_version":"plumb.axis_manifest/v1","id":"test","items":[]}"#,
        )
        .unwrap();

        lock_dir(&root).unwrap();
        validate_dir(&root).unwrap();
        let run = run_check_with_std(&entry, None, None).unwrap();
        assert!(
            run.report.diagnostics.is_empty(),
            "{:?}",
            run.report.diagnostics
        );
    }

    #[test]
    fn validate_rejects_duplicate_json_keys_even_when_artifact_hash_matches() {
        let dir = tempdir().unwrap();
        let root = dir.path();
        fs::write(
            root.join("main.plumb"),
            "artifact a : Axes from \"axes.json\"\n",
        )
        .unwrap();
        let path = root.join("axes.json");
        fs::write(
            &path,
            br#"{"schema_version":"plumb.axis_manifest/v1","id":"test","items":[]}"#,
        )
        .unwrap();
        let (lock_path, mut lock) = lock_dir(root).unwrap();
        let bytes = b"{\"items\":[{\"id\":1,\"id\":2}]}";
        fs::write(&path, bytes).unwrap();
        let pin = lock.artifacts.get_mut("axes.json").unwrap();
        pin.sha256 = sha256_hex(bytes);
        pin.byte_length = bytes.len() as u64;
        fs::write(lock_path, serde_json::to_vec(&lock).unwrap()).unwrap();
        let artifact_path = path.canonicalize().unwrap();
        assert!(matches!(
            validate_dir(root),
            Err(RunnerError::Loader(LoaderError::InvalidDataArtifact { path: artifact, detail }))
                if artifact == artifact_path && detail.contains("duplicate JSON key `id`")
        ));
    }

    fn locked_check(target: &Path, std_root: Option<&Path>) -> Result<CheckRun, RunnerError> {
        run_check_with_policy(
            target,
            std_root,
            None,
            RunOptions {
                parent: None,
                cache: true,
                boltzmann: None,
                fix: None,
            },
            RunPolicy {
                locked: true,
                force: false,
            },
        )
    }

    #[test]
    fn locked_check_refuses_stale_and_unpinned_workspace_modules() {
        let dir = tempdir().unwrap();
        let root = dir.path();
        let claim = |value: u8| format!("claim two : 1 + 1 == {value}\n  by exact_rational\n");
        let entry = root.join("main.plumb");
        let bystander = root.join("notes/bystander.plumb");
        fs::create_dir(root.join("notes")).unwrap();
        fs::write(&entry, claim(2)).unwrap();
        fs::write(&bystander, claim(2)).unwrap();
        lock_dir(root).unwrap();
        check_lock_dir(root).unwrap();
        let run = locked_check(&entry, None).unwrap();
        assert_eq!(
            run.report.findings["two"].disposition.class_key(),
            "conditional_result"
        );

        // Locked runs verify even modules the entry never imports.
        fs::write(&bystander, claim(3)).unwrap();
        let stale = |result: Result<(), RunnerError>| {
            let error = result.unwrap_err();
            assert_eq!(error.exit_code(), 2, "{error}");
            assert!(
                matches!(
                    &error,
                    RunnerError::Loader(LoaderError::ModuleHashMismatch { path, .. })
                        if path.ends_with("notes/bystander.plumb")
                ),
                "{error}"
            );
        };
        stale(check_lock_dir(root).map(drop));
        stale(locked_check(&entry, None).map(drop));
        stale(locked_check(&bystander, None).map(drop));
        run_check_with_std(&entry, None, None).unwrap();
        run_check_with_std(&bystander, None, None).unwrap();

        fs::write(&bystander, claim(2)).unwrap();
        let scratch = root.join("scratch.plumb");
        fs::write(&scratch, claim(2)).unwrap();
        run_check_with_std(&scratch, None, None).unwrap();
        let error = locked_check(&scratch, None).unwrap_err();
        assert_eq!(error.exit_code(), 2);
        assert!(matches!(
            error,
            RunnerError::Loader(LoaderError::UnpinnedModule(path)) if path.ends_with("scratch.plumb")
        ));
        lock_dir(root).unwrap();
        locked_check(&scratch, None).unwrap();
    }

    #[test]
    fn si_scale_certified_quadrature_meets_the_latency_target() {
        // Comoving distance to z = 1 in metres, ~1e26: an absolute stopping width bisected every panel
        // to the depth cap here.
        let dir = tempdir().unwrap();
        let entry = dir.path().join("distance.plumb");
        fs::write(
            &entry,
            "theory flat_flrw {
  Omega_m : Dimensionless
  H0 : Hz
  def E(z : Dimensionless) = sqrt(Omega_m * (1 + z)^3 + 1 - Omega_m)
  def distance(z_s : Dimensionless) = integral(z in range(0, z_s), c / H0 / E(z))
}

claim metres : abs(flat_flrw.distance(1) - 1.0194754e26 m) <= 1e19 m
  at Omega_m = 0.3, H0 = 2.2685e-18 Hz
  by certified_quadrature
",
        )
        .unwrap();
        let started = std::time::Instant::now();
        let run = run_check_with_std(&entry, None, None).unwrap();
        let elapsed = started.elapsed();
        assert_eq!(
            run.report.findings["metres"].disposition.class_key(),
            "conditional_result"
        );
        // One second optimized. Unoptimized exact rational arithmetic is an order of magnitude slower, and
        // the old stopping rule was a further three orders slower than that.
        let budget = if cfg!(debug_assertions) { 60 } else { 1 };
        assert!(
            elapsed < std::time::Duration::from_secs(budget),
            "{elapsed:?}"
        );
    }

    #[test]
    fn checked_in_std_and_examples_lockfiles_pass_lock_check() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        check_lock_dir(&root.join("std")).expect("std/lock.json must be up to date");
        check_lock_dir(&root.join("examples")).expect("examples/plumb.lock must be up to date");
        check_lock_dir(&root.join("examples/cosmology/desi_bao.plumb"))
            .expect("locking by module file path must resolve ancestor plumb.lock");
    }

    #[test]
    fn lock_dir_and_check_lock_dir_handle_nested_file_targets_and_revisions() {
        let dir = tempdir().unwrap();
        let nested = dir.path().join("sub/deep");
        let data = dir.path().join("data");
        fs::create_dir_all(&nested).unwrap();
        fs::create_dir_all(&data).unwrap();
        let table = br#"{"schema_version":"plumb.table/v1","id":"vals","axis_manifest_sha256":"","columns":[],"rows":[]}"#;
        fs::write(data.join("vals.json"), table).unwrap();
        let mod_path = nested.join("demo.plumb");
        fs::write(&mod_path, "artifact v : Table from \"data/vals.json\"\n").unwrap();

        let (lock_path, lock1) = lock_dir(dir.path()).unwrap();
        assert_eq!(lock_path, dir.path().join("plumb.lock"));
        assert_eq!(lock1.modules["sub.deep.demo"].revision, 1);
        assert_eq!(lock1.modules["sub.deep.demo"].supersedes, None);

        // Checking by nested module path resolves the ancestor plumb.lock.
        check_lock_dir(&mod_path).unwrap();

        // Editing the module makes lock --check fail with exit code 2, and re-locking bumps revision.
        fs::write(
            &mod_path,
            "-- updated\nartifact v : Table from \"data/vals.json\"\n",
        )
        .unwrap();
        let err = check_lock_dir(&mod_path).expect_err("stale lockfile must fail");
        assert_eq!(err.exit_code(), 2);

        let (_, lock2) = lock_dir(&mod_path).unwrap();
        assert_eq!(lock2.modules["sub.deep.demo"].revision, 2);
        assert_eq!(lock2.modules["sub.deep.demo"].supersedes, Some(1));
        check_lock_dir(&mod_path).unwrap();

        // Tampering an artifact makes lock --check fail with exit code 2.
        fs::write(data.join("vals.json"), [table.as_slice(), b"\n"].concat()).unwrap();
        let art_err = check_lock_dir(dir.path()).expect_err("tampered artifact must fail");
        assert_eq!(art_err.exit_code(), 2);
    }

    #[test]
    fn parity_exports_exact_fixed_point_chi2_and_refuses_bad_inputs() {
        let dir = tempdir().unwrap();
        let referee = r#"assumptions StatisticalModel {
  stat.demo "Independent Gaussian noise."
}
assumptions CalibrationAndInstrument {
  cal.zp "Shared calibration zero-point."
}
assumptions PhysicalOntology {
  ontology.extra "Requires explicit grant."
}
roles demo {
  a : Dimensionless
  b : Dimensionless
  c : Dimensionless
}
nuisance zp : Dimensionless ~ gaussian(sigma = 1)
  assuming cal.zp, stat.demo
measurement obs_a : demo.a {
  value 10
  shared zp along 1
  noise gaussian(sigma = 1) assuming stat.demo
}
measurement obs_b : demo.b {
  value 12
  shared zp along 1
  noise gaussian(sigma = 1) assuming stat.demo
}
inference obs_c : demo.c {
  value 10
  noise gaussian(sigma = 1) assuming stat.demo
  conditioned on extra_model requires ontology.extra
}
def trial_mu = 20
scope demo_scope {
  check block_a: obs_a accept chi2 <= 4
  check block_b: obs_b accept chi2 <= 4
  check block_c: obs_c accept chi2 <= 4
}
"#;
        let candidate = r#"import referee
theory linear {
  mu : Dimensionless in [0, 30]
  nu : Dimensionless in [-1, 1]
  predict demo.a = mu
  predict demo.b = mu + nu
  predict demo.c = mu
}
"#;
        fs::write(dir.path().join("referee.plumb"), referee).unwrap();
        let cand_path = dir.path().join("candidate.plumb");
        fs::write(&cand_path, candidate).unwrap();
        lock_dir(dir.path()).unwrap();
        let points_path = dir.path().join("points.json");
        fs::write(
            &points_path,
            r#"[
  {"mu": "10", "nu": "0"},
  {"mu": "referee.trial_mu", "nu": "0"}
]"#,
        )
        .unwrap();

        let report = run_parity(&cand_path, None, "linear", "demo_scope", &points_path).unwrap();
        assert_eq!(report.schema_version, "plumb.parity/v1");
        assert_eq!(report.points.len(), 2);

        // Point 0 (mu = 10): obs_a residual 0 (var 2), obs_b residual 2 (var 2 -> chi2 = 2).
        // Joint cov = [[2, 1], [1, 2]], r = [0, 2], r^T C^-1 r = 8/3, logL = -4/3.
        let p0 = &report.points[0];
        let a0 = &p0.blocks["demo_scope::block_a"];
        assert_eq!(a0.disposition, "compared");
        assert_eq!(a0.chi2.as_deref(), Some("0"));
        assert_eq!(a0.log_likelihood.as_deref(), Some("0"));
        let b0 = &p0.blocks["demo_scope::block_b"];
        assert_eq!(b0.disposition, "compared");
        assert_eq!(b0.chi2.as_deref(), Some("2"));
        assert_eq!(b0.log_likelihood.as_deref(), Some("-1"));
        let c0 = &p0.blocks["demo_scope::block_c"];
        assert_eq!(c0.disposition, "blocked");
        let j0 = &p0.blocks["demo_scope::global_joint"];
        assert_eq!(j0.disposition, "compared");
        assert_eq!(j0.chi2.as_deref(), Some("8/3"));
        assert_eq!(j0.log_likelihood.as_deref(), Some("-4/3"));
        assert_eq!(
            j0.joint_blocks.as_deref(),
            Some("demo_scope::block_a,demo_scope::block_b")
        );

        // Point 1 (mu = 20): far off-optimum; must evaluate strictly at mu = 20 without searching.
        // obs_a residual -10 (var 2 -> chi2 = 50), obs_b residual -8 (var 2 -> chi2 = 32).
        // Joint cov = [[2, 1], [1, 2]], inv = [[2/3, -1/3], [-1/3, 2/3]], r = [-10, -8]
        // chi2 = (2*100 - 2*80 + 2*64)/3 = 168/3 = 56, logL = -28.
        let p1 = &report.points[1];
        let a1 = &p1.blocks["demo_scope::block_a"];
        assert_eq!(a1.disposition, "conflict");
        assert_eq!(a1.chi2.as_deref(), Some("50"));
        assert_eq!(a1.log_likelihood.as_deref(), Some("-25"));
        let b1 = &p1.blocks["demo_scope::block_b"];
        assert_eq!(b1.disposition, "conflict");
        assert_eq!(b1.chi2.as_deref(), Some("32"));
        assert_eq!(b1.log_likelihood.as_deref(), Some("-16"));
        let j1 = &p1.blocks["demo_scope::global_joint"];
        assert_eq!(j1.chi2.as_deref(), Some("56"));
        assert_eq!(j1.log_likelihood.as_deref(), Some("-28"));

        let single = dir.path().join("single.json");
        fs::write(&single, serde_json::to_vec(&p1.parameters).unwrap()).unwrap();
        let fresh = run_parity(&cand_path, None, "linear", "demo_scope", &single).unwrap();
        assert_eq!(p1.ir_sha256, fresh.points[0].ir_sha256);
        assert_eq!(p1.blocks, fresh.points[0].blocks);

        // A later point must report the same diagnostics (including repeated block errors)
        // as full elaboration of that point in isolation.
        for bad in [
            r#"{"mu":"20 m","nu":"0"}"#,
            r#"{"mu":"missing.value","nu":"0"}"#,
            r#"{"mu":"obs_a","nu":"0"}"#,
            r#"{"mu":"stat.demo","nu":"0"}"#,
            r#"{"mu":"linear","nu":"0"}"#,
            r#"{"mu":"zp","nu":"0"}"#,
            r#"{"mu":"1 +","nu":"0"}"#,
            r#"{"mu":"31","nu":"0"}"#,
            r#"{"mu":"20"}"#,
            r#"{"unexpected":"1"}"#,
        ] {
            let error = |body: &str| {
                fs::write(&single, body).unwrap();
                let err =
                    run_parity(&cand_path, None, "linear", "demo_scope", &single).unwrap_err();
                (err.exit_code(), err.to_string())
            };
            assert_eq!(
                error(&format!(r#"[{{"mu":"10","nu":"0"}},{bad}]"#)),
                error(bad)
            );
        }

        // Refusals: empty array, duplicate JSON key, unknown parameter, missing parameter(s),
        // out-of-box parameter, and unquoted numeric values (without leaking internal type names).
        for (name, body, expected_fragment) in [
            ("empty.json", "[]", "at least one parameter point"),
            (
                "dup.json",
                r#"{"mu": "10", "mu": "20", "nu": "0"}"#,
                "duplicate",
            ),
            (
                "unknown.json",
                r#"{"nope": "10"}"#,
                "unknown witness parameter",
            ),
            (
                "missing_one.json",
                r#"{"mu": "10"}"#,
                "missing parameter(s): nu",
            ),
            ("missing_all.json", "{}", "missing parameter(s): mu, nu"),
            (
                "out_of_box.json",
                r#"{"mu": "100", "nu": "0"}"#,
                "declared box",
            ),
            (
                "numeric.json",
                r#"{"mu": 10, "nu": "0"}"#,
                "expected a string",
            ),
            ("scalar_top.json", "42", "JSON object"),
        ] {
            let bad_path = dir.path().join(name);
            fs::write(&bad_path, body).unwrap();
            let err = run_parity(&cand_path, None, "linear", "demo_scope", &bad_path).unwrap_err();
            assert_eq!(err.exit_code(), 2, "{name}: {err}");
            let msg = err.to_string();
            assert!(
                msg.contains(expected_fragment),
                "{name}: expected `{expected_fragment}` in `{msg}`"
            );
            assert!(
                !msg.contains("ParityPointsInput"),
                "{name}: leaked Rust type name in `{msg}`"
            );
        }

        // Unit-bearing parsec-scaled parameter box (`km/s/Mpc`) enforces containment cleanly.
        let unit_referee = r#"assumptions StatisticalModel {
  stat.demo "Independent Gaussian noise."
}
roles cosmo {
  h0 : km/s/Mpc
}
measurement local_h0 : cosmo.h0 as km/s/Mpc {
  value 73 km/s/Mpc
  noise gaussian(sigma = 1 km/s/Mpc) assuming stat.demo
}
scope h0_scope {
  check h0_fit: local_h0 accept chi2 <= 4
}
"#;
        let unit_candidate = r#"import unit_referee
theory h0_model {
  H0 in [60, 80] km/s/Mpc
  predict cosmo.h0 = H0
}
"#;
        fs::write(dir.path().join("unit_referee.plumb"), unit_referee).unwrap();
        let unit_cand_path = dir.path().join("unit_candidate.plumb");
        fs::write(&unit_cand_path, unit_candidate).unwrap();
        lock_dir(dir.path()).unwrap();

        let inside_path = dir.path().join("h0_inside.json");
        fs::write(&inside_path, r#"{"H0": "72 km/s/Mpc"}"#).unwrap();
        let unit_report =
            run_parity(&unit_cand_path, None, "h0_model", "h0_scope", &inside_path).unwrap();
        assert_eq!(
            unit_report.points[0].blocks["h0_scope::h0_fit"]
                .chi2
                .as_deref(),
            Some("1")
        );

        let outside_path = dir.path().join("h0_outside.json");
        fs::write(&outside_path, r#"{"H0": "95 km/s/Mpc"}"#).unwrap();
        let outside_err =
            run_parity(&unit_cand_path, None, "h0_model", "h0_scope", &outside_path).unwrap_err();
        assert_eq!(outside_err.exit_code(), 2);
        assert!(outside_err.to_string().contains("declared box"));
    }
}

#[cfg(test)]
mod correlated_tests {
    use super::*;

    #[test]
    fn planck_pair_accepts_a_declared_dimensioned_covariance() {
        let dir = tempfile::tempdir().unwrap();
        let entry = dir.path().join("pair.plumb");
        let source = r#"
import std.cosmology.cmb.planck_2018
theory planck_pair {
  assume ontology.cold_dark_matter, regime.flat_lcdm_background, ontology.standard_neutrinos_neff3046, ontology.standard_bbn_recombination, ontology.planck_base_gravity
  predict cosmo.hubble_constant = 67.36 km/s/Mpc
  predict cosmo.drag_horizon = 147.09 Mpc
}
assumption stat.joint_pair: StatisticalModel
correlated pair: planck_2018_h0, planck_2018_rd cov 0.0367 km/s assuming stat.joint_pair
compare joint_marginals: planck_2018_h0, planck_2018_rd ~ planck_pair
  accept chi2 <= 9 by consistency_graph
"#;
        fs::write(&entry, source).unwrap();
        let check = run_check_with_std(&entry, None, None).unwrap();
        let finding = &check.report.findings["joint_marginals"];
        assert!(
            matches!(
                finding.disposition,
                crate::domain::Disposition::Evaluated {
                    outcome: crate::domain::Outcome::Compared { .. }
                }
            ),
            "{finding:?}"
        );
        assert!(
            finding
                .assumptions
                .assumptions
                .contains_key("stat.joint_pair")
        );
        fs::write(&entry, source.replace("0.0367 km/s", "0.0367 s")).unwrap();
        assert!(
            run_check_with_std(&entry, None, None)
                .unwrap_err()
                .to_string()
                .contains("P0301")
        );
    }
}
