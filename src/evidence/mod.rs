use crate::domain::{AttemptEnvelope, AuditBody, ExecutionState, Receipt};
use sha2::{Digest, Sha256};
use std::fs;
use std::io::Write;
use std::path::Path;
use std::time::{SystemTime, UNIX_EPOCH};
use thiserror::Error;

#[derive(Debug, Error)]
pub enum EvidenceError {
    #[error("attempt directory already exists and cannot be overwritten: {0}")]
    AttemptExists(String),
    #[error("i/o error: {0}")]
    Io(#[from] std::io::Error),
    #[error("serialization error: {0}")]
    Serialize(#[from] serde_json::Error),
}

pub fn sha256_hex(bytes: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    let digest = hasher.finalize();
    let mut out = String::with_capacity(64);
    for b in digest {
        out.push_str(&format!("{b:02x}"));
    }
    out
}

pub fn sha256_file(path: &Path) -> Result<(String, u64), EvidenceError> {
    let bytes = fs::read(path)?;
    let len = bytes.len() as u64;
    Ok((sha256_hex(&bytes), len))
}

pub fn hash_audit_body(body: &AuditBody) -> Result<String, EvidenceError> {
    let bytes = serde_json::to_vec(body)?;
    Ok(sha256_hex(&bytes))
}

/// Unkeyed SHA-256 attempt digest. Detects tampering or mismatch across receipt
/// payload, envelope execution/target/version metadata, and predecessor links;
/// non-repudiation relies on the caller's append-only attempt store.
pub(crate) fn attempt_digest(
    body: &str,
    inputs: &str,
    std_lock: &str,
    parent: Option<&str>,
    execution: &ExecutionState,
    target: &str,
    plumb_version: &str,
) -> Result<String, EvidenceError> {
    let bytes = serde_json::to_vec(&(
        body,
        inputs,
        std_lock,
        parent,
        execution,
        target,
        plumb_version,
    ))?;
    Ok(format!("attempt-{}", sha256_hex(&bytes)))
}

pub struct ReceiptMetadata {
    pub predecessor_attempt_id: Option<String>,
    pub target: String,
    pub std_lock_sha256: String,
    pub inputs_sha256: String,
    pub execution: ExecutionState,
}

pub fn build_receipt(meta: ReceiptMetadata, body: AuditBody) -> Result<Receipt, EvidenceError> {
    let body_sha256 = hash_audit_body(&body)?;
    let ir_sha256 = body.ir_sha256.clone();
    let secs = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0);
    let timestamp_utc = format!("unix:{secs}");
    let plumb_version = env!("CARGO_PKG_VERSION").to_string();
    Ok(Receipt {
        schema_version: "plumb.receipt/v1".to_string(),
        envelope: AttemptEnvelope {
            certificate_memo_hits: Vec::new(),
            attempt_id: attempt_digest(
                &body_sha256,
                &meta.inputs_sha256,
                &meta.std_lock_sha256,
                meta.predecessor_attempt_id.as_deref(),
                &meta.execution,
                &meta.target,
                &plumb_version,
            )?,
            predecessor_attempt_id: meta.predecessor_attempt_id,
            timestamp_utc,
            plumb_version,
            target: meta.target,
            std_lock_sha256: meta.std_lock_sha256,
            inputs_sha256: meta.inputs_sha256,
            ir_sha256,
            body_sha256,
            execution: meta.execution,
        },
        body,
    })
}

pub fn write_receipt_atomic(
    attempt_dir: &Path,
    receipt: &Receipt,
    markdown_report: &str,
) -> Result<(), EvidenceError> {
    if let Some(parent) = attempt_dir.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)?;
    }
    match fs::create_dir(attempt_dir) {
        Ok(()) => {}
        Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => {
            return Err(EvidenceError::AttemptExists(
                attempt_dir.display().to_string(),
            ));
        }
        Err(err) => return Err(EvidenceError::Io(err)),
    }

    let mut receipt_bytes = serde_json::to_vec_pretty(receipt)?;
    receipt_bytes.push(b'\n');
    let tmp_receipt = attempt_dir.join(".receipt.json.tmp");
    let final_receipt = attempt_dir.join("receipt.json");
    {
        let mut f = fs::File::create(&tmp_receipt)?;
        f.write_all(&receipt_bytes)?;
        f.sync_all()?;
    }
    fs::rename(&tmp_receipt, &final_receipt)?;

    let tmp_report = attempt_dir.join(".report.md.tmp");
    let final_report = attempt_dir.join("report.md");
    {
        let mut f = fs::File::create(&tmp_report)?;
        f.write_all(markdown_report.as_bytes())?;
        f.sync_all()?;
    }
    fs::rename(&tmp_report, &final_report)?;

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::CoverageMatrix;
    use std::collections::BTreeMap;
    use tempfile::tempdir;

    fn sample_receipt() -> Receipt {
        let body = AuditBody {
            backend_point: None,
            audit_summary: None,
            schema_version: "plumb.audit_body/v1".to_string(),
            ir_sha256: "0".repeat(64),
            scope_id: None,
            scope_notes: BTreeMap::new(),
            coverage: CoverageMatrix::default(),
            findings: BTreeMap::new(),
            expectations: BTreeMap::new(),
            emitted: BTreeMap::new(),
        };
        build_receipt(
            ReceiptMetadata {
                predecessor_attempt_id: None,
                target: "demo.plumb".to_string(),
                std_lock_sha256: "1".repeat(64),
                inputs_sha256: "2".repeat(64),
                execution: ExecutionState::Completed,
            },
            body,
        )
        .unwrap()
    }

    #[test]
    fn write_receipt_atomic_creates_nested_attempt_and_refuses_existing() {
        let dir = tempdir().unwrap();
        let attempt = dir.path().join("nested/attempt-1");
        let receipt = sample_receipt();

        write_receipt_atomic(&attempt, &receipt, "# report\n").unwrap();
        assert!(attempt.join("receipt.json").is_file());
        assert!(attempt.join("report.md").is_file());

        let err = write_receipt_atomic(&attempt, &receipt, "# report\n").unwrap_err();
        assert!(matches!(err, EvidenceError::AttemptExists(_)), "{err:?}");
    }
}
