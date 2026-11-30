use crate::check::{Report, check_with_modules};
use crate::domain::json::{StrictJsonError, parse_json_strict};
use crate::domain::{ComparisonVerdict, ExecutionState, Receipt};
use crate::evaluate::compare_receipts;
use crate::evidence::{
    EvidenceError, ReceiptMetadata, build_receipt, sha256_hex, write_receipt_atomic,
};
use crate::loader::{
    LoaderError, Lockfile, check_lockfile_up_to_date, find_workspace_root_for_file,
    load_and_verify_lockfile, load_program, write_lockfile_atomic,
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

#[cfg(test)]
mod tests {
    use super::*;
    use tempfile::tempdir;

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
        fs::write(data.join("vals.json"), b"{\"v\":1}\n").unwrap();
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
        fs::write(data.join("vals.json"), b"{\"v\":2}\n").unwrap();
        let art_err = check_lock_dir(dir.path()).expect_err("tampered artifact must fail");
        assert_eq!(art_err.exit_code(), 2);
    }
}
