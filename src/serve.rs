//! `plumb serve`: newline-delimited JSON requests on stdin, one response line each on stdout.
//! A response's `result` is the JSON value the matching CLI command prints with `--json`.
//!
//! The process reading stdin only relays lines to a worker (`plumb serve --worker`) that holds
//! the warm caches. Release builds abort on panic, and a stack overflow aborts in any build,
//! so a failing request cannot be caught in-process. When the worker dies the relay answers that
//! request with `internal_error` and starts a fresh worker. Nothing the dead worker held in
//! memory survives, and its disk cache writes are atomic and authenticated, so later answers are
//! exactly those of a new server.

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
use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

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
    if !text.starts_with('{') {
        return Err("params must be a JSON object".into());
    }
    parse_json_strict(text.as_bytes(), "params").map_err(|e| e.to_string())
}

/// The request's `id`, echoed only from a well-formed object, never one of several duplicates.
fn echo_id(line: &[u8]) -> Option<Id> {
    let value = parse_json_strict::<serde_json::Value>(line, "request").ok()?;
    serde_json::from_value(value.as_object()?.get("id")?.clone()).ok()
}

/// Whether the params ask for an uncached evaluation; malformed params are rejected later.
fn no_cache(raw: Option<&RawValue>) -> bool {
    #[derive(Deserialize)]
    struct Flag {
        #[serde(default)]
        no_cache: bool,
    }
    raw.and_then(|raw| serde_json::from_str::<Flag>(raw.get()).ok())
        .is_some_and(|flag| flag.no_cache)
}

fn is_blank(line: &[u8]) -> bool {
    line.iter().all(u8::is_ascii_whitespace)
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
    fn answer(&mut self, line: &[u8]) -> Response {
        let Ok(text) = std::str::from_utf8(line) else {
            return invalid(None, "parse_error", "request: the line is not valid UTF-8");
        };
        let parsed = serde_json::from_str::<serde_json::Value>(text);
        if parsed.as_ref().is_ok_and(|v| !v.is_object()) {
            return invalid(None, "invalid_request", "request must be a JSON object");
        }
        let request: Request = match parse_json_strict(line, "request") {
            Ok(request) => request,
            Err(error) => {
                let code = if parsed.is_ok() {
                    "invalid_request"
                } else {
                    "parse_error"
                };
                return invalid(echo_id(line), code, error.to_string());
            }
        };
        let id = request.id;
        let raw = request.params.as_deref();
        if no_cache(raw)
            && let Err(error) = plumb::loader::verify_embedded_std_once()
        {
            return Response::Answer {
                id,
                exit_code: 3,
                result: None,
                message: Some(error.to_string()),
                modules: None,
            };
        }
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

fn io_error(error: std::io::Error) -> (i32, String) {
    (3, error.to_string())
}

pub(super) fn run(worker: bool) -> Result<(), (i32, String)> {
    if worker { serve() } else { relay() }
}

/// Answers each request line in this process, holding the caches warm between requests.
fn serve() -> Result<(), (i32, String)> {
    let mut server = Server {
        cache: CheckCache::in_memory(),
    };
    let mut input = std::io::stdin().lock();
    let mut stdout = std::io::stdout().lock();
    let mut line = Vec::new();
    loop {
        line.clear();
        if input.read_until(b'\n', &mut line).map_err(io_error)? == 0 {
            return Ok(());
        }
        if is_blank(&line) {
            continue;
        }
        let response = server.answer(line.trim_ascii_end());
        let text = serde_json::to_string(&response).map_err(|e| (3, e.to_string()))?;
        writeln!(stdout, "{text}")
            .and_then(|()| stdout.flush())
            .map_err(io_error)?;
    }
}

struct Worker {
    child: Child,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
}

impl Worker {
    fn start() -> Result<Self, (i32, String)> {
        let exe = std::env::current_exe().map_err(io_error)?;
        let mut child = Command::new(exe)
            .args(["serve", "--worker"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .map_err(io_error)?;
        let input = child.stdin.take().ok_or((3, "worker stdin".to_owned()))?;
        let output = child.stdout.take().ok_or((3, "worker stdout".to_owned()))?;
        Ok(Self {
            child,
            input,
            output: BufReader::new(output),
        })
    }

    /// The worker's one response line, or `None` if it stopped before completing it.
    fn ask(&mut self, line: &[u8]) -> Option<Vec<u8>> {
        self.input.write_all(line).ok()?;
        if !line.ends_with(b"\n") {
            self.input.write_all(b"\n").ok()?;
        }
        self.input.flush().ok()?;
        let mut response = Vec::new();
        self.output.read_until(b'\n', &mut response).ok()?;
        response.ends_with(b"\n").then_some(response)
    }

    fn stop(mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// Relays request lines to a worker, replacing it with a fresh one whenever it dies.
fn relay() -> Result<(), (i32, String)> {
    let mut worker = Worker::start()?;
    let mut input = std::io::stdin().lock();
    let mut stdout = std::io::stdout().lock();
    let mut line = Vec::new();
    loop {
        line.clear();
        if input.read_until(b'\n', &mut line).map_err(io_error)? == 0 {
            break;
        }
        if is_blank(&line) {
            continue;
        }
        let response = match worker.ask(&line) {
            Some(response) => response,
            None => {
                std::mem::replace(&mut worker, Worker::start()?).stop();
                let error = invalid(
                    echo_id(line.trim_ascii_end()),
                    "internal_error",
                    "the checker stopped while answering this request; it was restarted with nothing held in memory",
                );
                let mut text = serde_json::to_vec(&error).map_err(|e| (3, e.to_string()))?;
                text.push(b'\n');
                text
            }
        };
        stdout
            .write_all(&response)
            .and_then(|()| stdout.flush())
            .map_err(io_error)?;
    }
    drop(worker.input);
    let status = worker.child.wait().map_err(io_error)?;
    if status.success() {
        Ok(())
    } else {
        Err((3, format!("serve worker exited with {status}")))
    }
}
