use plumb_domain::verdict::AuditInputs;
use plumb_domain::{AttemptEnvelope, AuditBody, ExecutionState, Receipt};
use sha2::{Digest, Sha256};
use std::fs;
use std::io::Write;
use std::path::Path;
use std::sync::OnceLock;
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

/// Pin the running executable before a long-lived worker accepts requests.
pub fn compiler_sha256() -> Result<&'static str, EvidenceError> {
    static DIGEST: OnceLock<String> = OnceLock::new();
    if let Some(digest) = DIGEST.get() {
        return Ok(digest);
    }
    #[cfg(target_os = "linux")]
    let mut file = fs::File::open("/proc/self/exe")?;
    #[cfg(not(target_os = "linux"))]
    let mut file = fs::File::open(std::env::current_exe()?)?;
    let mut hash = Sha256::new();
    std::io::copy(&mut file, &mut hash)?;
    Ok(DIGEST.get_or_init(|| format!("{:x}", hash.finalize())))
}

/// Unkeyed SHA-256 over every stable envelope field, including the body digest.
/// A trusted copy of the receipt is still needed to authenticate its origin.
pub(crate) fn attempt_digest(envelope: &AttemptEnvelope) -> Result<String, EvidenceError> {
    let stable = AttemptEnvelope {
        attempt_id: String::new(),
        timestamp_utc: String::new(),
        certificate_memo_hits: Vec::new(),
        ..envelope.clone()
    };
    Ok(format!(
        "attempt-{}",
        sha256_hex(&serde_json::to_vec(&stable)?)
    ))
}

pub struct ReceiptMetadata {
    pub predecessor_attempt_id: Option<String>,
    pub target: String,
    pub workspace_lock_sha256: Option<String>,
    pub audit: Option<AuditInputs>,
    pub std_lock_sha256: String,
    pub inputs_sha256: String,
    pub execution: ExecutionState,
}

pub fn build_receipt(meta: ReceiptMetadata, body: AuditBody) -> Result<Receipt, EvidenceError> {
    let secs = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0);
    let mut envelope = AttemptEnvelope {
        certificate_memo_hits: Vec::new(),
        attempt_id: String::new(),
        predecessor_attempt_id: meta.predecessor_attempt_id,
        timestamp_utc: format!("unix:{secs}"),
        plumb_version: env!("CARGO_PKG_VERSION").to_string(),
        build_id: env!("PLUMB_BUILD_ID").to_string(),
        compiler_sha256: compiler_sha256()?.to_owned(),
        target: meta.target,
        workspace_lock_sha256: meta.workspace_lock_sha256,
        audit: meta.audit,
        std_lock_sha256: meta.std_lock_sha256,
        inputs_sha256: meta.inputs_sha256,
        ir_sha256: body.ir_sha256.clone(),
        body_sha256: hash_audit_body(&body)?,
        execution: meta.execution,
    };
    envelope.attempt_id = attempt_digest(&envelope)?;
    Ok(Receipt {
        schema_version: "plumb.receipt/v1".to_string(),
        envelope,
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
