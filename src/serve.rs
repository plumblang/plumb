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
    AuditArgs, CheckOptions, CliError, DenyStatus, Inspection, Out, check_command, goals_command,
    show_command,
};
use clap::ValueEnum;
use plumb::domain::json::parse_json_strict;
use plumb::loader::ArtifactStats;
use plumb::runner::modules::{CheckCache, ModuleStats};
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
    Requirements,
    Why,
    Expand,
    Impact,
    Discover,
    Coverage,
    Forecast,
    Goals,
    Axioms,
    Show,
    Compare,
    Diff,
    Replay,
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
    offline: bool,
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
    #[serde(default)]
    case: Option<String>,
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
    class: Option<PathBuf>,
    #[serde(default)]
    class_sha256: Option<String>,
    #[serde(default)]
    camb: Option<PathBuf>,
    #[serde(default)]
    camb_sha256: Option<String>,
    #[serde(default)]
    camb_template_sha256: Option<String>,
    #[serde(default)]
    std: Option<PathBuf>,
    #[serde(default)]
    locked: bool,
    #[serde(default)]
    no_cache: bool,
    #[serde(default)]
    offline: bool,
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
    #[serde(default)]
    case: Option<String>,
    target: Option<PathBuf>,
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
    #[serde(default)]
    offline: bool,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct AxiomsParams {
    #[serde(default)]
    case: Option<String>,
    target: PathBuf,
    #[serde(default)]
    theory: Option<String>,
    #[serde(default)]
    scope: Option<String>,
    #[serde(default)]
    obligation: Option<String>,
    #[serde(default)]
    std: Option<PathBuf>,
    #[serde(default)]
    locked: bool,
    #[serde(default)]
    no_cache: bool,
    #[serde(default)]
    offline: bool,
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
        #[serde(skip_serializing_if = "Option::is_none")]
        artifacts: Option<ArtifactStats>,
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
    offline: bool,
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
        let mut out = Out::Capture(None);
        let before = self.cache.stats;
        let artifacts_before = self.cache.artifact_stats();
        let mut fresh = CheckCache::default();
        let (outcome, cached) = match request.method {
            Method::Forecast => {
                let args: super::forecast::Args = match params(raw) {
                    Ok(p) => p,
                    Err(message) => return invalid(Some(id), "invalid_params", message),
                };
                let cached = !args.no_cache;
                let cache = if cached { &mut self.cache } else { &mut fresh };
                (
                    super::forecast::command(args, true, self.offline, &mut out, cache),
                    cached,
                )
            }
            Method::Coverage => {
                let args: super::coverage::Args = match params(raw) {
                    Ok(p) => p,
                    Err(message) => return invalid(Some(id), "invalid_params", message),
                };
                let cached = !args.no_cache;
                let cache = if cached { &mut self.cache } else { &mut fresh };
                (
                    super::coverage::command(args, true, self.offline, &mut out, cache),
                    cached,
                )
            }
            Method::Discover => match params(raw) {
                Ok(args) => (super::discover::command(args, true, &mut out), false),
                Err(message) => return invalid(Some(id), "invalid_params", message),
            },
            Method::Expand | Method::Impact => {
                let query = if matches!(request.method, Method::Expand) {
                    params::<super::inspect::Expand>(raw).map(super::inspect::Query::from)
                } else {
                    params::<super::inspect::Impact>(raw).map(super::inspect::Query::from)
                };
                let query = match query {
                    Ok(query) => query,
                    Err(message) => return invalid(Some(id), "invalid_params", message),
                };
                let cached = query.cached();
                let cache = if cached { &mut self.cache } else { &mut fresh };
                (
                    super::inspect::command(query, true, self.offline, &mut out, cache),
                    cached,
                )
            }
            Method::Check | Method::Audit => {
                let (target, options, audit, req_offline) =
                    match check_request(&request.method, raw) {
                        Ok(parts) => parts,
                        Err(message) => return invalid(Some(id), "invalid_params", message),
                    };
                let cached = !options.no_cache;
                let cache = if cached { &mut self.cache } else { &mut fresh };
                (
                    check_command(
                        true,
                        self.offline || req_offline,
                        target,
                        options,
                        audit,
                        &mut out,
                        cache,
                    ),
                    cached,
                )
            }
            Method::Goals | Method::Requirements => {
                let p: GoalsParams = match params(raw) {
                    Ok(p) => p,
                    Err(message) => return invalid(Some(id), "invalid_params", message),
                };
                let cache = if p.no_cache {
                    &mut fresh
                } else {
                    &mut self.cache
                };
                let inspection = Inspection {
                    case: p.case,
                    theory: p.theory,
                    scope: p.scope,
                    std: p.std,
                    locked: p.locked,
                    no_cache: p.no_cache,
                    offline: self.offline || p.offline,
                };
                let outcome = if matches!(request.method, Method::Requirements) {
                    let valid = match p.target.as_deref() {
                        Some(path) => inspection.validate(path, false),
                        None => inspection.scope_only().map(|_| ()),
                    };
                    if let Err(message) = valid {
                        return invalid(Some(id), "invalid_params", message);
                    }
                    super::inspection::requirements(
                        true, p.target, false, inspection, &mut out, cache,
                    )
                } else {
                    let Some(target) = p.target else {
                        return invalid(Some(id), "invalid_params", "goals requires a target");
                    };
                    goals_command(true, target, inspection, &mut out, cache)
                };
                (outcome, !p.no_cache)
            }
            Method::Axioms | Method::Why => {
                let p: AxiomsParams = match params(raw) {
                    Ok(p) => p,
                    Err(message) => return invalid(Some(id), "invalid_params", message),
                };
                let inspection = Inspection {
                    case: p.case,
                    theory: p.theory,
                    scope: p.scope,
                    std: p.std,
                    locked: p.locked,
                    no_cache: p.no_cache,
                    offline: self.offline || p.offline,
                };
                let cache = if p.no_cache {
                    &mut fresh
                } else {
                    &mut self.cache
                };
                if matches!(request.method, Method::Why) {
                    let Some(obligation) = p.obligation else {
                        return invalid(
                            Some(id),
                            "invalid_params",
                            "why requires an exact obligation ID",
                        );
                    };
                    if let Err(message) = inspection.validate(&p.target, true) {
                        return invalid(Some(id), "invalid_params", message);
                    }
                    let cached = !p.no_cache && super::inspection::is_module(&p.target);
                    (
                        super::inspection::why(
                            true,
                            p.target,
                            &obligation,
                            inspection,
                            &mut out,
                            cache,
                        ),
                        cached,
                    )
                } else {
                    let outcome = super::axioms_command(
                        true,
                        p.target,
                        inspection,
                        p.obligation,
                        &mut out,
                        cache,
                    );
                    (outcome, !p.no_cache)
                }
            }
            Method::Show => {
                let p: ShowParams = match params(raw) {
                    Ok(p) => p,
                    Err(message) => return invalid(Some(id), "invalid_params", message),
                };
                (show_command(true, &p.target, &mut out), false)
            }
            Method::Compare => {
                let p = match params(raw) {
                    Ok(p) => p,
                    Err(message) => return invalid(Some(id), "invalid_params", message),
                };
                (super::receipts::compare(true, p, &mut out), false)
            }
            Method::Diff => {
                let p = match params(raw) {
                    Ok(p) => p,
                    Err(message) => return invalid(Some(id), "invalid_params", message),
                };
                (super::receipts::diff(true, p, &mut out), false)
            }
            Method::Replay => {
                let p = match params(raw) {
                    Ok(p) => p,
                    Err(message) => return invalid(Some(id), "invalid_params", message),
                };
                (super::receipts::replay(true, p, &mut out), false)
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
            Err(CliError::Message(code, message)) => (code, Some(message)),
            Err(CliError::Rendered(code, text)) => (code, (!text.is_empty()).then_some(text)),
        };
        let stats = self.cache.stats.since(before);
        let artifacts = self.cache.artifact_stats().since(artifacts_before);
        Response::Answer {
            id,
            exit_code,
            result: match out {
                Out::Capture(result) => result,
                Out::Stdout => None,
            },
            message,
            modules: (cached && exit_code <= 1).then_some(stats),
            artifacts: (cached && exit_code <= 1).then_some(artifacts),
        }
    }
}

fn check_request(
    method: &Method,
    raw: Option<&RawValue>,
) -> Result<(PathBuf, CheckOptions, Option<AuditArgs>, bool), String> {
    let (target, options, audit, offline) = if let Method::Audit = method {
        let p: AuditParams = params(raw)?;
        backend_params(&p)?;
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
            case: p.case,
            theory: p.theory,
            scope: p.scope,
            witness: p.witness,
            fix: p.fix,
            class: p.class.map(|path| (path, p.class_sha256)),
            camb: p.camb.map(|path| (path, p.camb_sha256)),
            camb_template_sha256: p.camb_template_sha256,
        };
        (p.target, options, Some(audit), p.offline)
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
        (p.target, options, None, p.offline)
    };
    if options.force && options.out.is_none() {
        return Err("`force` requires `out`".into());
    }
    Ok((target, options, audit, offline))
}

/// The CLI's argument rules for the CLASS and CAMB backend options.
fn backend_params(p: &AuditParams) -> Result<(), String> {
    if p.case.is_some()
        && (p.theory.is_some()
            || p.scope.is_some()
            || p.fix.is_some()
            || p.witness.is_some()
            || p.class.is_some()
            || p.camb.is_some())
    {
        return Err(
            "a named audit supplies its own theory, scope, fixed values and witness".into(),
        );
    }
    let pins = [
        (
            "class_sha256",
            p.class_sha256.is_some(),
            "class",
            p.class.is_some(),
        ),
        (
            "camb_sha256",
            p.camb_sha256.is_some(),
            "camb",
            p.camb.is_some(),
        ),
        (
            "camb_template_sha256",
            p.camb_template_sha256.is_some(),
            "camb",
            p.camb.is_some(),
        ),
    ];
    if let Some((pin, _, backend, _)) = pins.iter().find(|(_, pin, _, backend)| *pin && !backend) {
        return Err(format!("`{pin}` requires `{backend}`"));
    }
    let (backend, pinned) = match (&p.class, &p.camb) {
        (Some(_), Some(_)) => return Err("`camb` cannot be used with `class`".into()),
        (Some(_), None) => ("class", p.class_sha256.is_some()),
        (None, Some(_)) => ("camb", p.camb_sha256.is_some()),
        (None, None) => return Ok(()),
    };
    if p.locked && !pinned {
        return Err(format!(
            "`locked` requires `{backend}_sha256` to pin the backend executable"
        ));
    }
    match (&p.witness, &p.fix) {
        (Some(_), _) => Err(format!("`{backend}` cannot be used with `witness`")),
        (_, Some(_)) => Err(format!("`{backend}` cannot be used with `fix`")),
        _ => Ok(()),
    }
}

fn io_error(error: std::io::Error) -> (i32, String) {
    (3, error.to_string())
}

pub(super) fn run(worker: bool, offline: bool) -> Result<(), CliError> {
    if worker {
        serve(offline)
    } else {
        relay(offline)
    }
}

/// Answers each request line in this process, holding the caches warm between requests.
fn serve(offline: bool) -> Result<(), CliError> {
    let mut server = Server {
        cache: CheckCache::in_memory(),
        offline,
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
    fn start(offline: bool) -> Result<Self, CliError> {
        let exe = std::env::current_exe().map_err(io_error)?;
        let mut cmd = Command::new(exe);
        if offline {
            cmd.arg("--offline");
        }
        let mut child = cmd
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
fn relay(offline: bool) -> Result<(), CliError> {
    let mut worker = Worker::start(offline)?;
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
                std::mem::replace(&mut worker, Worker::start(offline)?).stop();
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
        Err(CliError::Message(
            3,
            format!("serve worker exited with {status}"),
        ))
    }
}
