//! `plumb serve`: newline-delimited JSON requests on stdin, one response line each on stdout.
//! A response's `result` is exactly what the matching CLI command prints with `--json`.

use super::{
    AuditArgs, AxiomsQuery, CheckOptions, DenyStatus, Out, check_command, goals_command,
    show_command,
};
use clap::ValueEnum;
use plumb::domain::json::parse_json_strict;
use plumb::runner::modules::{CheckCache, ModuleStats};
use plumb::runner::{AuditSelection, RunPolicy};
use serde::{Deserialize, Serialize};
use serde_json::value::RawValue;
use std::io::{BufRead, Write};
use std::path::PathBuf;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
enum Id {
    Number(u64),
    Text(String),
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum Method {
    Check,
    Audit,
    Goals,
    Axioms,
    Show,
    Invalidate,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    id: Id,
    method: Method,
    #[serde(default)]
    params: Option<Box<RawValue>>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct CheckParams {
    target: PathBuf,
    #[serde(default)]
    std: Option<PathBuf>,
    #[serde(default)]
    locked: bool,
    #[serde(default)]
    no_cache: bool,
    #[serde(default)]
    out: Option<PathBuf>,
    #[serde(default)]
    force: bool,
    #[serde(default)]
    parent: Option<PathBuf>,
    #[serde(default)]
    deny: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct AuditParams {
    target: PathBuf,
    #[serde(default)]
    theory: Option<String>,
    #[serde(default)]
    scope: Option<String>,
    #[serde(default)]
    witness: Option<PathBuf>,
    #[serde(default)]
    fix: Option<PathBuf>,
    #[serde(default)]
    std: Option<PathBuf>,
    #[serde(default)]
    locked: bool,
    #[serde(default)]
    no_cache: bool,
    #[serde(default)]
    out: Option<PathBuf>,
    #[serde(default)]
    force: bool,
    #[serde(default)]
    parent: Option<PathBuf>,
    #[serde(default)]
    deny: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct GoalsParams {
    target: PathBuf,
    #[serde(default)]
    theory: Option<String>,
    #[serde(default)]
    scope: Option<String>,
    #[serde(default)]
    std: Option<PathBuf>,
    #[serde(default)]
    locked: bool,
    #[serde(default)]
    no_cache: bool,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct AxiomsParams {
    target: PathBuf,
    #[serde(default)]
    theory: Option<String>,
    #[serde(default)]
    scope: Option<String>,
    #[serde(default)]
    claim: Option<String>,
    #[serde(default)]
    std: Option<PathBuf>,
    #[serde(default)]
    no_cache: bool,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ShowParams {
    target: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct InvalidateParams {}

#[derive(Serialize)]
struct ProtocolError {
    code: &'static str,
    message: String,
}

#[derive(Serialize)]
#[serde(untagged)]
enum Response {
    Answer {
        id: Id,
        exit_code: i32,
        #[serde(skip_serializing_if = "Option::is_none")]
        result: Option<Box<RawValue>>,
        #[serde(skip_serializing_if = "Option::is_none")]
        message: Option<String>,
        #[serde(skip_serializing_if = "Option::is_none")]
        modules: Option<ModuleStats>,
    },
    Error {
        id: Option<Id>,
        error: ProtocolError,
    },
}

fn invalid(id: Option<Id>, code: &'static str, message: impl Into<String>) -> Response {
    Response::Error {
        id,
        error: ProtocolError {
            code,
            message: message.into(),
        },
    }
}

fn params<T: for<'de> Deserialize<'de>>(raw: Option<&RawValue>) -> Result<T, String> {
    let text = raw.map_or("{}", RawValue::get);
    parse_json_strict(text.as_bytes(), "params").map_err(|e| e.to_string())
}

fn deny(statuses: &[String]) -> Result<Vec<DenyStatus>, String> {
    statuses
        .iter()
        .map(|s| DenyStatus::from_str(s, false).map_err(|_| format!("unknown deny status `{s}`")))
        .collect()
}

struct Server {
    cache: CheckCache,
}

impl Server {
    fn answer(&mut self, line: &str) -> Response {
        let request: Request = match parse_json_strict(line.as_bytes(), "request") {
            Ok(request) => request,
            Err(error) => {
                // Echo the id only from a well-formed object, never one of several duplicates.
                let value = parse_json_strict::<serde_json::Value>(line.as_bytes(), "request");
                let id = value
                    .as_ref()
                    .ok()
                    .and_then(|v| serde_json::from_value(v.get("id")?.clone()).ok());
                let code = if serde_json::from_str::<serde_json::Value>(line).is_ok() {
                    "invalid_request"
                } else {
                    "parse_error"
                };
                return invalid(id, code, error.to_string());
            }
        };
        let id = request.id;
        let raw = request.params.as_deref();
        let mut out = Out::Capture(None);
        let before = self.cache.stats;
        let mut fresh = CheckCache::default();
        let (outcome, checked) = match request.method {
            Method::Check | Method::Audit => {
                let (target, options, audit) = match check_request(&request.method, raw) {
                    Ok(parts) => parts,
                    Err(message) => return invalid(Some(id), "invalid_params", message),
                };
                let cache = if options.no_cache {
                    &mut fresh
                } else {
                    &mut self.cache
                };
                (
                    check_command(true, target, options, audit, &mut out, cache),
                    true,
                )
            }
            Method::Goals => {
                let p: GoalsParams = match params(raw) {
                    Ok(p) => p,
                    Err(message) => return invalid(Some(id), "invalid_params", message),
                };
                let cache = if p.no_cache {
                    &mut fresh
                } else {
                    &mut self.cache
                };
                let outcome = goals_command(
                    true,
                    &p.target,
                    AuditSelection {
                        theory: p.theory.as_deref(),
                        scope: p.scope.as_deref(),
                        witness: None,
                    },
                    p.std,
                    RunPolicy {
                        locked: p.locked,
                        force: false,
                    },
                    !p.no_cache,
                    &mut out,
                    cache,
                );
                (outcome, true)
            }
            Method::Axioms => {
                let p: AxiomsParams = match params(raw) {
                    Ok(p) => p,
                    Err(message) => return invalid(Some(id), "invalid_params", message),
                };
                let query = AxiomsQuery {
                    theory: p.theory,
                    scope: p.scope,
                    claim: p.claim,
                    std: p.std,
                    no_cache: p.no_cache,
                };
                let cache = if p.no_cache {
                    &mut fresh
                } else {
                    &mut self.cache
                };
                let outcome = super::axioms_command(true, p.target, query, &mut out, cache);
                (outcome, true)
            }
            Method::Show => {
                let p: ShowParams = match params(raw) {
                    Ok(p) => p,
                    Err(message) => return invalid(Some(id), "invalid_params", message),
                };
                (show_command(true, &p.target, &mut out), false)
            }
            Method::Invalidate => {
                if let Err(message) = params::<InvalidateParams>(raw) {
                    return invalid(Some(id), "invalid_params", message);
                }
                self.cache.clear_memory();
                (Ok(()), false)
            }
        };
        let (exit_code, message) = match outcome {
            Ok(()) => (0, None),
            Err((code, message)) => (code, (!message.is_empty()).then_some(message)),
        };
        let stats = self.cache.stats.since(before);
        Response::Answer {
            id,
            exit_code,
            result: match out {
                Out::Capture(result) => result,
                Out::Stdout => None,
            },
            message,
            modules: checked.then_some(stats),
        }
    }
}

fn check_request(
    method: &Method,
    raw: Option<&RawValue>,
) -> Result<(PathBuf, CheckOptions, Option<AuditArgs>), String> {
    let (target, options, audit) = if let Method::Audit = method {
        let p: AuditParams = params(raw)?;
        let options = CheckOptions {
            no_cache: p.no_cache,
            locked: p.locked,
            out: p.out,
            force: p.force,
            std: p.std,
            parent: p.parent,
            deny: deny(&p.deny)?,
        };
        let audit = AuditArgs {
            theory: p.theory,
            scope: p.scope,
            witness: p.witness,
            fix: p.fix,
            class: None,
            camb: None,
            camb_template_sha256: None,
        };
        (p.target, options, Some(audit))
    } else {
        let p: CheckParams = params(raw)?;
        let options = CheckOptions {
            no_cache: p.no_cache,
            locked: p.locked,
            out: p.out,
            force: p.force,
            std: p.std,
            parent: p.parent,
            deny: deny(&p.deny)?,
        };
        (p.target, options, None)
    };
    if options.force && options.out.is_none() {
        return Err("`force` requires `out`".into());
    }
    Ok((target, options, audit))
}

pub(super) fn run() -> Result<(), (i32, String)> {
    let mut server = Server {
        cache: CheckCache::in_memory(),
    };
    let stdin = std::io::stdin();
    let mut stdout = std::io::stdout().lock();
    for line in stdin.lock().lines() {
        let line = line.map_err(|e| (3, e.to_string()))?;
        if line.trim().is_empty() {
            continue;
        }
        let response = server.answer(&line);
        let text = serde_json::to_string(&response).map_err(|e| (3, e.to_string()))?;
        writeln!(stdout, "{text}")
            .and_then(|()| stdout.flush())
            .map_err(|e| (3, e.to_string()))?;
    }
    Ok(())
}
