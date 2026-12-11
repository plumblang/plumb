use super::protocol::*;
use super::workspace::{Workspace, normalize_path, uri_path};
use plumb_syntax::lexer::MATH_LETTERS;
use serde::de::DeserializeOwned;
use serde_json::{Value, json};
use std::io::{self, BufRead, Read, Write};
use std::path::PathBuf;

const MAX_HEADERS: usize = 16 * 1024;
const MAX_MESSAGE: usize = 64 * 1024 * 1024;

/// Serve LSP over standard input and output, returning success on shutdown followed by exit.
pub fn run_stdio() -> io::Result<bool> {
    serve(&mut io::stdin().lock(), &mut io::stdout().lock())
}

#[derive(Clone, Copy, PartialEq)]
enum State {
    Starting,
    Running,
    Shutdown,
}

struct Error(i32, &'static str);

const INVALID_REQUEST: Error = Error(-32600, "Invalid Request");
const METHOD_NOT_FOUND: Error = Error(-32601, "Method not found");
const INVALID_PARAMS: Error = Error(-32602, "Invalid params");
const NOT_INITIALIZED: Error = Error(-32002, "Server not initialized");

fn serve(reader: &mut impl BufRead, writer: &mut impl Write) -> io::Result<bool> {
    let mut state = State::Starting;
    let mut workspace = Workspace::new()?;
    while let Some(body) = read_frame(reader)? {
        let message: Value = match serde_json::from_slice(&body) {
            Ok(message) => message,
            Err(_) => {
                respond(writer, &Value::Null, Err(Error(-32700, "Parse error")))?;
                continue;
            }
        };
        let id = message.get("id");
        let valid_id = id.filter(|id| id.is_string() || id.as_i64().is_some());
        let method = message.get("method").and_then(Value::as_str);
        if message.get("jsonrpc").and_then(Value::as_str) != Some("2.0")
            || method.is_none()
            || (id.is_some() && valid_id.is_none())
        {
            respond(
                writer,
                valid_id.unwrap_or(&Value::Null),
                Err(INVALID_REQUEST),
            )?;
            continue;
        }
        let method = method.unwrap();
        let params = &message["params"];
        if let Some(id) = valid_id {
            let result = request(&mut state, &mut workspace, method, params);
            respond(writer, id, result)?;
        } else if method == "exit" {
            return Ok(state == State::Shutdown);
        } else if state == State::Running {
            notification(&mut workspace, method, params, writer)?;
        }
    }
    Ok(false)
}

fn request(
    state: &mut State,
    workspace: &mut Workspace,
    method: &str,
    params: &Value,
) -> Result<Value, Error> {
    if *state == State::Shutdown || (method == "initialize" && *state != State::Starting) {
        return Err(INVALID_REQUEST);
    }
    if method == "initialize" {
        let init: InitializeParams = decode(params)?;
        workspace.roots = if let Some(folders) = init.workspace_folders {
            folders
                .iter()
                .filter_map(|folder| uri_path(&folder.uri))
                .collect()
        } else if let Some(uri) = init.root_uri {
            uri_path(&uri).into_iter().collect()
        } else {
            init.root_path.map(PathBuf::from).into_iter().collect()
        };
        workspace.roots.retain(|path| path.is_absolute());
        for root in &mut workspace.roots {
            *root = normalize_path(root);
        }
        *state = State::Running;
        return Ok(json!({
            "capabilities": {
                "positionEncoding": "utf-16",
                "textDocumentSync": {"openClose": true, "change": 1, "save": {"includeText": true}},
                "hoverProvider": true,
                "definitionProvider": true,
                "documentSymbolProvider": true,
                "documentFormattingProvider": true,
                "completionProvider": {"triggerCharacters": ["\\"]},
            },
            "serverInfo": {"name": "plumb", "version": env!("CARGO_PKG_VERSION")}
        }));
    }
    if *state == State::Starting {
        return Err(NOT_INITIALIZED);
    }
    match method {
        "shutdown" => {
            *state = State::Shutdown;
            Ok(Value::Null)
        }
        "textDocument/hover" => {
            let query: PositionParams = decode(params)?;
            Ok(workspace.hover(&query.text_document.uri, query.position).map_or(Value::Null, |(range, value)| {
                json!({"contents": {"kind": "markdown", "value": value}, "range": range})
            }))
        }
        "textDocument/definition" => {
            let query: PositionParams = decode(params)?;
            Ok(json!(
                workspace.definition(&query.text_document.uri, query.position)
            ))
        }
        "textDocument/completion" => {
            let query: PositionParams = decode(params)?;
            let Some((prefix, range)) = workspace
                .buffers
                .get(&query.text_document.uri)
                .and_then(|buffer| buffer.doc.math_prefix(query.position))
            else {
                return Ok(json!([]));
            };
            Ok(Value::Array(
                MATH_LETTERS
                    .iter()
                    .filter(|(name, _)| name.starts_with(prefix))
                    .map(|&(name, letter)| {
                        json!({
                            "label": format!("\\{name}"),
                            "detail": format!("{letter} (U+{:04X})", letter as u32),
                            "textEdit": { "range": range, "newText": letter },
                        })
                    })
                    .collect(),
            ))
        }
        "textDocument/documentSymbol" => {
            let query: DocumentParams = decode(params)?;
            let symbols = workspace
                .buffers
                .get(&query.document.uri)
                .into_iter()
                .flat_map(|buffer| {
                    buffer
                        .doc
                        .symbols()
                        .iter()
                        .map(|symbol| symbol.document_symbol(&buffer.doc))
                })
                .collect::<Vec<_>>();
            Ok(json!(symbols))
        }
        "textDocument/formatting" => {
            let query: DocumentParams = decode(params)?;
            let edit = workspace
                .buffers
                .get(&query.document.uri)
                .and_then(|buffer| buffer.doc.formatted());
            Ok(match edit {
                Some((range, new_text)) => json!([{"range": range, "newText": new_text}]),
                None => json!([]),
            })
        }
        _ => Err(METHOD_NOT_FOUND),
    }
}

fn notification(
    workspace: &mut Workspace,
    method: &str,
    params: &Value,
    writer: &mut impl Write,
) -> io::Result<()> {
    match method {
        "textDocument/didOpen" => {
            let Ok(OpenParams { document }) = decode(params) else {
                return Ok(());
            };
            workspace.open(document.uri, document.version, document.text);
        }
        "textDocument/didChange" => {
            let Ok(change) = decode::<ChangeParams>(params) else {
                return Ok(());
            };
            let document = change.text_document;
            let Some(buffer) = workspace.buffers.get(&document.uri) else {
                return Ok(());
            };
            if document.version <= buffer.version
                || change
                    .content_changes
                    .iter()
                    .any(|change| change.range.is_some())
            {
                return Ok(());
            }
            let Some(change) = change.content_changes.into_iter().last() else {
                return Ok(());
            };
            workspace.open(document.uri, document.version, change.text);
        }
        "textDocument/didSave" => {
            let Ok(save) = decode::<SaveParams>(params) else {
                return Ok(());
            };
            let uri = save.text_document.uri;
            if let Some(text) = save.text
                && let Some(buffer) = workspace.buffers.get(&uri)
            {
                workspace.open(uri, buffer.version, text);
            }
        }
        "textDocument/didClose" => {
            let Ok(DocumentParams { document }) = decode(params) else {
                return Ok(());
            };
            if !workspace.close(&document.uri) {
                return Ok(());
            }
            publish(writer, &document.uri, None, &[])?;
        }
        _ => return Ok(()),
    }

    workspace.refresh();
    for (uri, buffer) in &workspace.buffers {
        let diagnostics = &buffer.snapshot.as_ref().unwrap().diagnostics;
        publish(writer, uri, Some(buffer.version), diagnostics)?;
    }
    Ok(())
}

fn decode<T: DeserializeOwned>(params: &Value) -> Result<T, Error> {
    T::deserialize(params).map_err(|_| INVALID_PARAMS)
}

fn publish(
    writer: &mut impl Write,
    uri: &str,
    version: Option<i32>,
    diagnostics: &[super::analysis::EditorDiagnostic],
) -> io::Result<()> {
    let mut params = json!({"uri": uri, "diagnostics": diagnostics});
    if let Some(version) = version {
        params["version"] = json!(version);
    }
    write_frame(
        writer,
        &json!({
            "jsonrpc": "2.0",
            "method": "textDocument/publishDiagnostics",
            "params": params,
        }),
    )
}

fn respond(writer: &mut impl Write, id: &Value, result: Result<Value, Error>) -> io::Result<()> {
    let response = match result {
        Ok(result) => json!({"jsonrpc": "2.0", "id": id, "result": result}),
        Err(Error(code, message)) => json!({
            "jsonrpc": "2.0", "id": id, "error": {"code": code, "message": message},
        }),
    };
    write_frame(writer, &response)
}

fn read_frame(reader: &mut impl BufRead) -> io::Result<Option<Vec<u8>>> {
    let invalid = |message| io::Error::new(io::ErrorKind::InvalidData, message);
    let incomplete = || io::Error::new(io::ErrorKind::UnexpectedEof, "incomplete LSP header");
    let mut length = None;
    let mut total = 0;
    loop {
        let mut line = String::new();
        let read = reader
            .take((MAX_HEADERS - total + 1) as u64)
            .read_line(&mut line)?;
        if read == 0 {
            return if total == 0 {
                Ok(None)
            } else {
                Err(incomplete())
            };
        }
        total += read;
        if total > MAX_HEADERS {
            return Err(invalid("LSP headers are too large"));
        }
        let line = line.strip_suffix("\r\n").ok_or_else(|| {
            if line.ends_with('\n') {
                invalid("LSP header lines must end with CRLF")
            } else {
                incomplete()
            }
        })?;
        if line.is_empty() {
            break;
        }
        let (name, value) = line
            .split_once(':')
            .ok_or_else(|| invalid("invalid LSP header"))?;
        if name.eq_ignore_ascii_case("Content-Length") {
            if length.is_some() {
                return Err(invalid("duplicate LSP Content-Length"));
            }
            length = Some(
                value
                    .trim()
                    .parse::<usize>()
                    .ok()
                    .filter(|length| *length <= MAX_MESSAGE)
                    .ok_or_else(|| invalid("invalid LSP Content-Length"))?,
            );
        }
    }
    let mut bytes = vec![0; length.ok_or_else(|| invalid("missing LSP Content-Length"))?];
    reader.read_exact(&mut bytes)?;
    Ok(Some(bytes))
}

fn write_frame(writer: &mut impl Write, value: &Value) -> io::Result<()> {
    let body = serde_json::to_vec(value)?;
    write!(writer, "Content-Length: {}\r\n\r\n", body.len())?;
    writer.write_all(&body)?;
    writer.flush()
}
