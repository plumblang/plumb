use crate::check::{MemoryStore, Report, check};
use crate::domain::json::{StrictJsonError, parse_json_strict};
use crate::domain::{ComparisonVerdict, ExecutionState, Receipt};
use crate::evaluate::compare_receipts;
use crate::evidence::{
    EvidenceError, ReceiptMetadata, build_receipt, sha256_hex, write_receipt_atomic,
};
use crate::report::render_markdown;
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

pub fn load_nearby_artifacts(target: &Path) -> (MemoryStore, BTreeMap<String, String>) {
    let mut store = MemoryStore::default();
    let mut digests = BTreeMap::new();
    let mut dirs = Vec::new();
    if let Some(parent) = target.parent() {
        dirs.push(parent.join("data"));
        if let Some(grand) = parent.parent() {
            dirs.push(grand.join("data"));
        }
    }
    dirs.push(PathBuf::from("examples/data"));
    for dir in dirs {
        let Ok(entries) = fs::read_dir(&dir) else {
            continue;
        };
        let mut files: Vec<PathBuf> = entries
            .flatten()
            .map(|e| e.path())
            .filter(|p| p.is_file())
            .collect();
        files.sort();
        for path in files {
            if let Ok(bytes) = fs::read(&path) {
                let digest = sha256_hex(&bytes);
                digests.insert(path.display().to_string(), digest.clone());
                store.insert(digest, bytes);
            }
        }
    }
    (store, digests)
}

pub fn run_check(target: &Path, out_dir: Option<&Path>) -> Result<CheckRun, RunnerError> {
    let bytes = fs::read(target).map_err(|source| RunnerError::IoPath {
        path: target.display().to_string(),
        source,
    })?;
    let text = String::from_utf8(bytes.clone()).map_err(|e| {
        RunnerError::Validation(format!("`{}` is not valid UTF-8: {e}", target.display()))
    })?;
    let file = SourceFile::new(target.display().to_string(), text);
    let (store, artifact_digests) = load_nearby_artifacts(target);
    let report = check(std::slice::from_ref(&file), &store);
    if report
        .diagnostics
        .iter()
        .any(|d| d.severity == Severity::Error)
    {
        let mut rendered = String::new();
        for d in &report.diagnostics {
            rendered.push_str(&render_diag(d, std::slice::from_ref(&file)));
        }
        return Err(RunnerError::Diagnostics {
            path: target.display().to_string(),
            rendered,
        });
    }

    let mut inputs_buf = Vec::new();
    inputs_buf.extend_from_slice(sha256_hex(&bytes).as_bytes());
    for digest in artifact_digests.values() {
        inputs_buf.push(b'\n');
        inputs_buf.extend_from_slice(digest.as_bytes());
    }
    let inputs_sha256 = sha256_hex(&inputs_buf);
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
            std_lock_sha256: sha256_hex(b"builtin-std-v0"),
            inputs_sha256,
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

pub fn validate_dir(root: &Path) -> Result<ValidationSummary, RunnerError> {
    if !root.exists() {
        return Err(RunnerError::Validation(format!(
            "validation root `{}` does not exist",
            root.display()
        )));
    }
    let mut plumb_files = Vec::new();
    let mut json_files = Vec::new();
    collect_files(root, &mut plumb_files, &mut json_files)?;
    plumb_files.sort();
    json_files.sort();

    let mut store = MemoryStore::default();
    for path in &json_files {
        let bytes = fs::read(path).map_err(|source| RunnerError::IoPath {
            path: path.display().to_string(),
            source,
        })?;
        let _: serde_json::Value = parse_json_strict(&bytes, &path.display().to_string())?;
        store.insert(sha256_hex(&bytes), bytes);
    }

    let mut total_findings = 0usize;
    for path in &plumb_files {
        let text = fs::read_to_string(path).map_err(|source| RunnerError::IoPath {
            path: path.display().to_string(),
            source,
        })?;
        let file = SourceFile::new(path.display().to_string(), text);
        let report = check(std::slice::from_ref(&file), &store);
        if report
            .diagnostics
            .iter()
            .any(|d| d.severity == Severity::Error)
        {
            let mut rendered = String::new();
            for d in &report.diagnostics {
                rendered.push_str(&render_diag(d, std::slice::from_ref(&file)));
            }
            return Err(RunnerError::Diagnostics {
                path: path.display().to_string(),
                rendered,
            });
        }
        for (name, holds) in &report.expectations {
            if !holds {
                return Err(RunnerError::Validation(format!(
                    "`{}`: declared expectation on `{name}` did not hold",
                    path.display()
                )));
            }
        }
        total_findings += report.findings.len();
    }

    Ok(ValidationSummary {
        root: root.display().to_string(),
        modules: plumb_files.len(),
        artifacts: json_files.len(),
        findings: total_findings,
    })
}

fn collect_files(
    dir: &Path,
    plumb_files: &mut Vec<PathBuf>,
    json_files: &mut Vec<PathBuf>,
) -> Result<(), RunnerError> {
    for entry in fs::read_dir(dir).map_err(|source| RunnerError::IoPath {
        path: dir.display().to_string(),
        source,
    })? {
        let entry = entry.map_err(|source| RunnerError::IoPath {
            path: dir.display().to_string(),
            source,
        })?;
        let path = entry.path();
        if path.is_dir() {
            collect_files(&path, plumb_files, json_files)?;
        } else if let Some(ext) = path.extension().and_then(|s| s.to_str()) {
            if ext == "plumb" {
                plumb_files.push(path);
            } else if ext == "json" {
                json_files.push(path);
            }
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
