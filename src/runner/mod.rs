use crate::check::{Report, check_with_modules};
use crate::domain::json::{StrictJsonError, parse_json_strict};
use crate::domain::{ComparisonVerdict, ExecutionState, Receipt};
use crate::evaluate::compare_receipts;
use crate::evidence::{
    EvidenceError, ReceiptMetadata, build_receipt, sha256_hex, write_receipt_atomic,
};
use crate::loader::{
    LoaderError, Lockfile, load_and_verify_lockfile, load_program, write_lockfile_atomic,
};
use crate::report::render_markdown;
use crate::stdlib::std_modules;
use crate::syntax::diag::{Severity, render as render_diag};
use crate::syntax::span::SourceFile;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use thiserror::Error;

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
    Diagnostics { path: String, rendered: String },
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
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CheckRun {
    pub report: Report,
    pub receipt: Receipt,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ValidationSummary {
    pub root: String,
    pub modules: usize,
    pub artifacts: usize,
    pub findings: usize,
}

fn default_std_root() -> Option<PathBuf> {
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
    let loaded = load_program(target, None, std_root)?;
    let mut library = std_modules();
    for (name, src) in &loaded.modules {
        library.insert(name.clone(), src.clone());
    }
    reassign_library_file_ids(&mut library);
    let report = check_with_modules(
        std::slice::from_ref(&loaded.entry_file),
        &library,
        &loaded.store,
    );
    if report
        .diagnostics
        .iter()
        .any(|d| d.severity == Severity::Error)
    {
        let mut all_sources = vec![loaded.entry_file.clone()];
        all_sources.extend(library.values().cloned());
        let mut rendered = String::new();
        for d in &report.diagnostics {
            rendered.push_str(&render_diag(d, &all_sources));
        }
        return Err(RunnerError::Diagnostics {
            path: target.display().to_string(),
            rendered,
        });
    }

    let attempt_id = format!(
        "attempt-{}",
        &report.ir_sha256[..12.min(report.ir_sha256.len())]
    );
    let body = report.to_audit_body(None);
    let receipt = build_receipt(
        ReceiptMetadata {
            attempt_id,
            predecessor_attempt_id: None,
            target: target.display().to_string(),
            std_lock_sha256: loaded.std_lock_sha256,
            inputs_sha256: loaded.inputs_sha256,
            execution: ExecutionState::Completed,
        },
        body,
    )?;

    if let Some(dir) = out_dir {
        let md = render_markdown(&receipt);
        write_receipt_atomic(dir, &receipt, &md)?;
    }

    Ok(CheckRun { report, receipt })
}

pub fn lock_dir(root: &Path) -> Result<(PathBuf, Lockfile), RunnerError> {
    let is_std = root.file_name().and_then(|s| s.to_str()) == Some("std");
    let (lock_name, prefix) = if is_std {
        ("lock.json", Some("std"))
    } else {
        ("plumb.lock", None)
    };
    let lock = write_lockfile_atomic(root, lock_name, prefix)?;
    Ok((root.join(lock_name), lock))
}

pub fn validate_dir(root: &Path) -> Result<ValidationSummary, RunnerError> {
    if !root.exists() {
        return Err(RunnerError::Validation(format!(
            "validation root `{}` does not exist",
            root.display()
        )));
    }
    let is_std = root.file_name().and_then(|s| s.to_str()) == Some("std");
    let lock_name = if is_std { "lock.json" } else { "plumb.lock" };
    let verified = load_and_verify_lockfile(root, lock_name)?;

    if is_std {
        verify_embedded_std_parity(&verified.modules)?;
    }

    let mut library = std_modules();
    for (name, src) in &verified.modules {
        library.insert(name.clone(), src.clone());
    }
    reassign_library_file_ids(&mut library);

    let mut total_findings = 0usize;
    for (mod_name, source) in &verified.modules {
        let report = check_with_modules(std::slice::from_ref(source), &library, &verified.store);
        if report
            .diagnostics
            .iter()
            .any(|d| d.severity == Severity::Error)
        {
            let mut all_sources = vec![source.clone()];
            all_sources.extend(library.values().cloned());
            let mut rendered = String::new();
            for d in &report.diagnostics {
                rendered.push_str(&render_diag(d, &all_sources));
            }
            return Err(RunnerError::Diagnostics {
                path: source.name.clone(),
                rendered,
            });
        }
        for (name, holds) in &report.expectations {
            if !holds {
                return Err(RunnerError::Validation(format!(
                    "`{mod_name}`: declared expectation on `{name}` did not hold"
                )));
            }
        }
        total_findings += report.findings.len();
    }

    Ok(ValidationSummary {
        root: root.display().to_string(),
        modules: verified.modules.len(),
        artifacts: verified.lockfile.artifacts.len(),
        findings: total_findings,
    })
}

fn reassign_library_file_ids(library: &mut BTreeMap<String, SourceFile>) {
    let mut std_idx = 0u32;
    let mut ws_idx = 1u32;
    for (name, src) in library.iter_mut() {
        if name.starts_with("std.") {
            src.id = crate::syntax::span::FileId(crate::stdlib::STD_FILE_ID_BASE + std_idx);
            std_idx += 1;
        } else {
            src.id = crate::syntax::span::FileId(ws_idx);
            ws_idx += 1;
        }
    }
}

fn verify_embedded_std_parity(
    disk_modules: &BTreeMap<String, SourceFile>,
) -> Result<(), RunnerError> {
    let embedded = std_modules();
    for (name, emb) in &embedded {
        let Some(disk) = disk_modules.get(name) else {
            return Err(RunnerError::Validation(format!(
                "embedded std module `{name}` is missing from on-disk `std/`"
            )));
        };
        if sha256_hex(emb.text.as_bytes()) != sha256_hex(disk.text.as_bytes()) {
            return Err(RunnerError::Validation(format!(
                "on-disk std module `{name}` differs from embedded `src/stdlib.rs`"
            )));
        }
    }
    for name in disk_modules.keys() {
        if !embedded.contains_key(name) {
            return Err(RunnerError::Validation(format!(
                "on-disk std module `{name}` is not registered in `src/stdlib.rs`"
            )));
        }
    }
    Ok(())
}

pub fn load_receipt(path: &Path) -> Result<Receipt, RunnerError> {
    let bytes = fs::read(path).map_err(|source| RunnerError::IoPath {
        path: path.display().to_string(),
        source,
    })?;
    let receipt: Receipt = parse_json_strict(&bytes, &path.display().to_string())?;
    if receipt.schema_version != "plumb.receipt/v1" {
        return Err(RunnerError::Validation(format!(
            "`{}` has unsupported receipt schema_version `{}` (expected `plumb.receipt/v1`)",
            path.display(),
            receipt.schema_version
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
