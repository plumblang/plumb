use super::{
    AuditRequest, AuditSelection, BUILD_ID, RunOptions, RunnerError, finish_run, has_lean_claims,
    read_attempt,
};
use crate::evidence::compiler_sha256;
use crate::loader::load_replay_program;
use plumb_domain::{ExecutionState, Receipt};
use plumb_evaluate::diff::{Change, diff_receipts};
use serde::Serialize;
use std::path::Path;

#[derive(Default)]
pub struct ReplayOptions<'a> {
    pub target: Option<&'a Path>,
    pub std_root: Option<&'a Path>,
    pub witness: Option<&'a Path>,
    pub fix: Option<&'a Path>,
}

#[derive(Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ReplayStatus {
    Reproduced,
    Mismatch,
}

#[derive(Debug, Serialize)]
pub struct ReplayResult {
    pub status: ReplayStatus,
    pub attempt_id: String,
    pub target: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub case: Option<String>,
    pub build_id: String,
    pub compiler_sha256: String,
    pub std_lock_sha256: String,
    pub workspace_lock_sha256: String,
    pub inputs_sha256: String,
    pub ir_sha256: String,
    pub expected_body_sha256: String,
    pub actual_body_sha256: String,
    pub scientific: Vec<Change>,
    pub policy: Vec<Change>,
    pub provenance: Vec<Change>,
}

fn require_match(field: &str, recorded: &str, actual: &str) -> Result<(), RunnerError> {
    if recorded != actual {
        return Err(RunnerError::Validation(format!(
            "replay {field} mismatch (recorded {recorded}, found {actual})"
        )));
    }
    Ok(())
}

fn verify_inputs(
    receipt: &Receipt,
    options: &ReplayOptions,
    named: bool,
) -> Result<(), RunnerError> {
    let audit = receipt.envelope.audit.as_ref();
    if named && audit.is_none() {
        return Err(RunnerError::Validation(
            "named audit is missing its recorded audit inputs".into(),
        ));
    }
    for (flag, pin, supplied) in [
        (
            "--witness",
            audit.and_then(|a| a.witness_sha256.as_ref()),
            options.witness,
        ),
        (
            "--fix",
            audit.and_then(|a| a.fix_sha256.as_ref()),
            options.fix,
        ),
    ] {
        match (pin.filter(|_| !named), supplied) {
            (Some(digest), None) => {
                return Err(RunnerError::Validation(format!(
                    "replay requires the original `{flag} <file>` (SHA-256 {digest})"
                )));
            }
            (None, Some(_)) => {
                return Err(RunnerError::Validation(format!(
                    "this receipt does not take an external `{flag}` file"
                )));
            }
            _ => {}
        }
    }
    Ok(())
}

/// Replay only native obligations. No tool discovery, private memo or output directory.
pub fn run_replay(path: &Path, options: ReplayOptions<'_>) -> Result<ReplayResult, RunnerError> {
    let receipt = read_attempt(path)?;
    let archived = &receipt.envelope;
    if archived.execution != ExecutionState::Completed {
        return Err(RunnerError::Validation(
            "cannot replay an attempt that did not complete".into(),
        ));
    }
    if let Some(point) = &receipt.body.backend_point {
        return Err(RunnerError::Validation(format!(
            "offline replay does not run external numerical backends (recorded {} executable SHA-256 {})",
            point.backend, point.executable_sha256
        )));
    }
    require_match(
        "Plumb version",
        &archived.plumb_version,
        env!("CARGO_PKG_VERSION"),
    )?;
    require_match("build_id", &archived.build_id, BUILD_ID)?;
    require_match(
        "compiler_sha256",
        &archived.compiler_sha256,
        compiler_sha256()?,
    )?;
    let lock = archived.workspace_lock_sha256.as_deref().ok_or_else(|| {
        RunnerError::Validation(
            "receipt has no verified workspace lock. Replay requires a check or audit archived with `--locked`.".into(),
        )
    })?;
    let case = receipt
        .body
        .audit_summary
        .as_ref()
        .and_then(|s| s.experiment.as_ref())
        .map(|e| e.name.as_str());
    verify_inputs(&receipt, &options, case.is_some())?;
    let target = options
        .target
        .unwrap_or_else(|| Path::new(&archived.target));
    if target.extension().is_none_or(|ext| ext != "plumb") || !target.is_file() {
        return Err(RunnerError::Validation(format!(
            "replay needs the original .plumb file at `{}`. Supply its local path with `--target <file>`.",
            target.display()
        )));
    }
    let inputs = archived.audit.as_ref();
    let mut loaded = load_replay_program(
        target,
        options.std_root,
        inputs.map(|a| a.scope.as_str()),
        case,
    )?;
    require_match(
        "std_lock_sha256",
        &archived.std_lock_sha256,
        &loaded.std_lock_sha256,
    )?;
    require_match(
        "workspace_lock_sha256",
        lock,
        loaded.workspace_lock_sha256.as_deref().unwrap_or("missing"),
    )?;

    let run = RunOptions {
        std_root: options.std_root,
        cache: false,
        offline: true,
        locked: true,
        fix: options.fix,
        ..Default::default()
    };
    let request = if let Some(record) = inputs {
        let selection = AuditSelection {
            theory: case.is_none().then_some(record.theory.as_str()),
            scope: case.is_none().then_some(record.scope.as_str()),
            witness: options.witness,
        };
        let named = case.map(if record.entry_checks {
            super::NamedAudit::Entry
        } else {
            super::NamedAudit::Scope
        });
        let request = AuditRequest::read(target, &mut loaded, selection, named, run)?;
        let actual = &request.inputs;
        if actual.entry_checks != record.entry_checks {
            return Err(RunnerError::Validation(
                "audit entry checks do not match the selected experiment".into(),
            ));
        }
        require_match("audit theory", &record.theory, &actual.theory)?;
        require_match("audit scope", &record.scope, &actual.scope)?;
        for (field, expected, found) in [
            (
                "witness SHA-256",
                &record.witness_sha256,
                &actual.witness_sha256,
            ),
            (
                "fixed coordinates SHA-256",
                &record.fix_sha256,
                &actual.fix_sha256,
            ),
        ] {
            require_match(
                field,
                expected.as_deref().unwrap_or("absent"),
                found.as_deref().unwrap_or("absent"),
            )?;
        }
        Some(request)
    } else {
        None
    };
    require_match(
        "inputs_sha256 (sources, artifacts and selection)",
        &archived.inputs_sha256,
        &loaded.inputs_sha256,
    )?;

    let audit = request.as_ref().map(AuditRequest::audit);
    let parsed = plumb_check::ParsedProgram::read(
        std::slice::from_ref(&loaded.entry_file),
        &loaded.modules,
        audit.is_some(),
        &mut loaded.parses,
    );
    let report = match parsed.and_then(|p| match (&request, &audit) {
        (Some(r), Some(a)) if r.inputs.entry_checks => p.prepare_entry_check(&loaded.store, a),
        _ => p.prepare(&loaded.store, audit.as_ref()),
    }) {
        Err(diagnostics) => plumb_check::empty_report(diagnostics),
        Ok(prepared) => {
            if has_lean_claims(&prepared) {
                return Err(RunnerError::Validation(
                    "offline replay does not run external Lean or Lake proofs".into(),
                ));
            }
            require_match(
                "ir_sha256",
                &archived.ir_sha256,
                &prepared.program.ir_sha256,
            )?;
            let record = request
                .as_ref()
                .and_then(|r| r.experiment.as_ref())
                .map(|plan| plan.record(&prepared))
                .transpose()?;
            let mut report = plumb_check::check_with_lean_evidence(
                &prepared,
                &Default::default(),
                audit.as_ref(),
            );
            if let Some(summary) = &mut report.audit_summary {
                summary.experiment = record;
            }
            report
        }
    };
    let replayed = finish_run(
        target,
        run,
        loaded,
        report,
        None,
        Vec::new(),
        request.map(|r| r.inputs),
    )?
    .receipt;
    let actual = &replayed.envelope;
    let (status, scientific, policy, provenance) =
        if archived.body_sha256 == actual.body_sha256 && receipt.body == replayed.body {
            (ReplayStatus::Reproduced, Vec::new(), Vec::new(), Vec::new())
        } else {
            let diff = diff_receipts(&receipt, &replayed)?;
            (
                ReplayStatus::Mismatch,
                diff.scientific,
                diff.policy,
                diff.provenance,
            )
        };
    Ok(ReplayResult {
        status,
        attempt_id: archived.attempt_id.clone(),
        target: actual.target.clone(),
        case: case.map(str::to_owned),
        build_id: actual.build_id.clone(),
        compiler_sha256: actual.compiler_sha256.clone(),
        std_lock_sha256: actual.std_lock_sha256.clone(),
        workspace_lock_sha256: lock.to_owned(),
        inputs_sha256: actual.inputs_sha256.clone(),
        ir_sha256: actual.ir_sha256.clone(),
        expected_body_sha256: archived.body_sha256.clone(),
        actual_body_sha256: actual.body_sha256.clone(),
        scientific,
        policy,
        provenance,
    })
}
