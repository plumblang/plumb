use crate::bridges::BridgeRegistry;
use crate::catalogue::{
    Catalogue, CatalogueError, load_catalogue, load_run_spec, parse_json_strict,
};
use crate::domain::{ComparisonVerdict, ExecutionState, Receipt};
use crate::evaluate::{CheckerRegistry, compare_receipts, evaluate_audit};
use crate::evidence::{EvidenceError, build_receipt, sha256_hex, write_receipt_atomic};
use crate::report::render_markdown;
use std::fs;
use std::path::Path;
use thiserror::Error;

#[derive(Debug, Error)]
pub enum RunnerError {
    #[error(transparent)]
    Catalogue(#[from] CatalogueError),
    #[error(transparent)]
    Evidence(#[from] EvidenceError),
    #[error("i/o error: {0}")]
    Io(#[from] std::io::Error),
    #[error("serialization error: {0}")]
    Json(#[from] serde_json::Error),
}

impl RunnerError {
    pub fn exit_code(&self) -> i32 {
        match self {
            RunnerError::Catalogue(_) => 2,
            RunnerError::Evidence(EvidenceError::AttemptExists(_)) => 2,
            RunnerError::Evidence(_) | RunnerError::Io(_) | RunnerError::Json(_) => 3,
        }
    }
}

pub fn registry_digest(bridges: &BridgeRegistry, checkers: &CheckerRegistry) -> String {
    let payload = serde_json::json!({
        "bridges": bridges.list(),
        "checkers": checkers.list(),
    });
    let bytes = serde_json::to_vec(&payload).unwrap_or_default();
    sha256_hex(&bytes)
}

pub fn validate_catalogue_dir(catalogue_root: &Path) -> Result<Catalogue, RunnerError> {
    Ok(load_catalogue(catalogue_root)?)
}

pub fn run_audit(
    catalogue_root: &Path,
    spec_path: &Path,
    out_dir: Option<&Path>,
) -> Result<Receipt, RunnerError> {
    let catalogue = load_catalogue(catalogue_root)?;
    let (spec, spec_sha256) = load_run_spec(spec_path)?;
    let scope_key = (spec.scope_id.clone(), spec.scope_revision);
    let Some(scope) = catalogue.scopes.get(&scope_key) else {
        return Err(CatalogueError::MissingReference {
            kind: "scope".to_string(),
            id: format!("{}@v{}", spec.scope_id, spec.scope_revision),
        }
        .into());
    };

    let bridges = BridgeRegistry::builtin();
    let checkers = CheckerRegistry::builtin();
    let body = evaluate_audit(&spec, scope, &catalogue.entries, &bridges, &checkers);
    let attempt_id = format!("attempt-{}", &spec_sha256[..12]);
    let receipt = build_receipt(
        attempt_id,
        None,
        registry_digest(&bridges, &checkers),
        spec_sha256,
        ExecutionState::Completed,
        body,
    )?;

    if let Some(dir) = out_dir {
        let md = render_markdown(&receipt);
        write_receipt_atomic(dir, &receipt, &md)?;
    }

    Ok(receipt)
}

pub fn load_receipt(path: &Path) -> Result<Receipt, RunnerError> {
    let bytes = fs::read(path)?;
    let receipt: Receipt = parse_json_strict(&bytes, &path.display().to_string())?;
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
