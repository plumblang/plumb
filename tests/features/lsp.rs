use serde_json::{Value, json};
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::Path;
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{self, Receiver};
use std::time::Duration;

struct Client {
    child: Child,
    stdin: Option<ChildStdin>,
    messages: Receiver<Value>,
    notifications: Vec<Value>,
    next_id: i32,
}

impl Client {
    fn start(root: &Path) -> Self {
        let mut child = Command::new(env!("CARGO_BIN_EXE_plumb"))
            .arg("lsp")
            .current_dir(root)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let stdin = child.stdin.take();
        let mut reader = BufReader::new(child.stdout.take().unwrap());
        let (send, messages) = mpsc::channel();
        std::thread::spawn(move || {
            loop {
                let mut line = String::new();
                if reader.read_line(&mut line).unwrap() == 0 {
                    break;
                }
                let length: usize = line
                    .strip_prefix("Content-Length: ")
                    .unwrap()
                    .trim()
                    .parse()
                    .unwrap();
                line.clear();
                reader.read_line(&mut line).unwrap();
                assert_eq!(line, "\r\n");
                let mut payload = vec![0; length];
                reader.read_exact(&mut payload).unwrap();
                if send
                    .send(serde_json::from_slice(&payload).unwrap())
                    .is_err()
                {
                    break;
                }
            }
        });
        Self {
            child,
            stdin,
            messages,
            notifications: Vec::new(),
            next_id: 1,
        }
    }

    fn send(&mut self, message: Value) {
        self.send_raw(&serde_json::to_vec(&message).unwrap());
    }

    fn send_raw(&mut self, message: &[u8]) {
        let mut frame = format!(
            "content-length: {}\r\nContent-Type: application/vscode-jsonrpc; charset=utf-8\r\n\r\n",
            message.len()
        )
        .into_bytes();
        frame.extend_from_slice(message);
        self.stdin.as_mut().unwrap().write_all(&frame).unwrap();
    }

    fn receive(&self) -> Value {
        self.messages.recv_timeout(Duration::from_secs(30)).unwrap()
    }

    fn request(&mut self, method: &str, params: Value) -> Value {
        let id = self.next_id;
        self.next_id += 1;
        self.send(json!({"jsonrpc": "2.0", "id": id, "method": method, "params": params}));
        loop {
            let message = self.receive();
            if message.get("id") == Some(&json!(id)) {
                return message;
            }
            assert!(message.get("method").is_some(), "{message}");
            self.notifications.push(message);
        }
    }

    fn notify(&mut self, method: &str, params: Value) {
        self.send(json!({"jsonrpc": "2.0", "method": method, "params": params}));
    }

    fn initialize(&mut self, root: &Path) -> Value {
        let result = self.request(
            "initialize",
            json!({
                "processId": null,
                "capabilities": {
                    "general": {"positionEncodings": ["utf-8", "utf-16"]},
                    "textDocument": {"documentSymbol": {"hierarchicalDocumentSymbolSupport": true}},
                },
                "workspaceFolders": [{"uri": uri(root), "name": "workspace"}],
            }),
        );
        assert!(result.get("error").is_none(), "{result}");
        self.notify("initialized", json!({}));
        result["result"].clone()
    }

    fn open(&mut self, uri: &str, text: &str) -> Value {
        self.notify(
            "textDocument/didOpen",
            json!({
                "textDocument": {"uri": uri, "languageId": "plumb", "version": 1, "text": text}
            }),
        );
        self.diagnostics(uri, Some(1))
    }

    fn change(&mut self, uri: &str, version: i32, text: &str) {
        self.notify(
            "textDocument/didChange",
            json!({
                "textDocument": {"uri": uri, "version": version},
                "contentChanges": [{"text": text}],
            }),
        );
    }

    fn diagnostics(&mut self, uri: &str, version: Option<i32>) -> Value {
        let matches = |message: &Value| {
            message["method"] == "textDocument/publishDiagnostics"
                && message["params"]["uri"] == uri
                && message["params"]["version"] == json!(version)
        };
        loop {
            if let Some(index) = self.notifications.iter().position(matches) {
                return self.notifications.remove(index)["params"]["diagnostics"].clone();
            }
            let message = self.receive();
            assert!(message.get("method").is_some(), "{message}");
            self.notifications.push(message);
        }
    }

    fn at(&mut self, method: &str, uri: &str, line: u32, character: u32) -> Value {
        let result = self.request(
            method,
            json!({
                "textDocument": {"uri": uri},
                "position": {"line": line, "character": character},
            }),
        );
        assert!(result.get("error").is_none(), "{result}");
        result["result"].clone()
    }

    fn hover(&mut self, uri: &str, line: u32, character: u32) -> String {
        let result = self.at("textDocument/hover", uri, line, character);
        assert_eq!(result["contents"]["kind"], "markdown", "{result}");
        result["contents"]["value"].as_str().unwrap().to_string()
    }

    fn finish(&mut self, shutdown: bool) {
        if shutdown {
            assert_eq!(
                self.request("shutdown", Value::Null),
                json!({
                    "jsonrpc":"2.0", "id": self.next_id - 1, "result": null,
                })
            );
            assert_eq!(
                self.request("custom/unknown", Value::Null)["error"]["code"],
                -32600
            );
        }
        self.notify("exit", Value::Null);
        self.stdin.take();
        let status = self.child.wait().unwrap();
        assert_eq!(status.code(), Some(if shutdown { 0 } else { 1 }));
    }
}

impl Drop for Client {
    fn drop(&mut self) {
        self.stdin.take();
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// Definition targets outside the open document come back with symlinks resolved
/// (`/var` is `/private/var` on macOS).
fn target_uri(path: &Path) -> String {
    uri(&path.canonicalize().unwrap())
}

fn uri(path: &Path) -> String {
    use std::fmt::Write;
    let mut uri = "file://".to_owned();
    let text = path.to_str().unwrap().replace('\\', "/");
    if !text.starts_with('/') {
        uri.push('/');
    }
    for byte in text.bytes() {
        if byte.is_ascii_alphanumeric() || matches!(byte, b'/' | b':' | b'-' | b'.' | b'_' | b'~') {
            uri.push(char::from(byte));
        } else {
            write!(uri, "%{byte:02X}").unwrap();
        }
    }
    uri
}

fn assert_empty(diagnostics: Value) {
    assert_eq!(diagnostics, json!([]), "{diagnostics:#}");
}

fn cached_file(uri: &str) -> std::path::PathBuf {
    let path = uri.strip_prefix("file://").unwrap();
    let mut bytes = path.bytes();
    let mut decoded = Vec::new();
    while let Some(byte) = bytes.next() {
        if byte == b'%' {
            let digit = |byte: u8| char::from(byte).to_digit(16).unwrap() as u8;
            decoded.push(digit(bytes.next().unwrap()) * 16 + digit(bytes.next().unwrap()));
        } else {
            decoded.push(byte);
        }
    }
    let path = String::from_utf8(decoded).unwrap();
    if cfg!(windows) {
        path.strip_prefix('/').unwrap().into()
    } else {
        path.into()
    }
}

#[test]
fn lifecycle_and_json_rpc_errors() {
    let root = tempfile::tempdir().unwrap();
    let mut client = Client::start(root.path());
    assert_eq!(
        client.request("custom/unknown", Value::Null)["error"]["code"],
        -32002
    );
    client.send_raw(b"{");
    assert_eq!(client.receive()["error"]["code"], -32700);
    client.send(json!({"jsonrpc": "2.0", "id": "request", "method": 1}));
    assert_eq!(
        client.receive(),
        json!({
            "jsonrpc": "2.0", "id": "request",
            "error": {"code": -32600, "message": "Invalid Request"},
        })
    );
    let result = client.initialize(root.path());
    let duplicate_id = client.next_id;
    assert_eq!(
        client.request("initialize", json!({"capabilities": {}})),
        json!({
            "jsonrpc": "2.0", "id": duplicate_id,
            "error": {"code": -32600, "message": "Invalid Request"},
        })
    );
    let capabilities = &result["capabilities"];
    assert_eq!(result["serverInfo"]["name"], "plumb");
    assert_eq!(capabilities["positionEncoding"], "utf-16");
    assert_eq!(capabilities["textDocumentSync"]["change"], 1);
    assert_eq!(capabilities["textDocumentSync"]["openClose"], true);
    for capability in [
        "hoverProvider",
        "definitionProvider",
        "documentSymbolProvider",
        "documentFormattingProvider",
    ] {
        assert_eq!(capabilities[capability], true);
    }
    client.notify("custom/ignored", json!({}));
    assert_eq!(
        client.request("custom/unknown", Value::Null)["error"]["code"],
        -32601
    );
    assert_eq!(
        client.request("textDocument/hover", json!({}))["error"]["code"],
        -32602
    );
    client.finish(true);

    let mut premature = Client::start(root.path());
    premature.initialize(root.path());
    premature.finish(false);
}

#[test]
fn rejects_malformed_headers() {
    let root = tempfile::tempdir().unwrap();
    for (header, message) in [
        ("Content-Length 2\r\n\r\n", "invalid LSP header"),
        (
            "Content-Length: 2\n\n",
            "LSP header lines must end with CRLF",
        ),
        (
            "Content-Length: 2\r\n\n",
            "LSP header lines must end with CRLF",
        ),
    ] {
        let mut child = Command::new(env!("CARGO_BIN_EXE_plumb"))
            .arg("lsp")
            .current_dir(root.path())
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        write!(child.stdin.take().unwrap(), "{header}{{}}").unwrap();
        let output = child.wait_with_output().unwrap();
        assert_eq!(output.status.code(), Some(3), "{header:?}");
        assert!(output.stdout.is_empty(), "{header:?}");
        assert_eq!(
            String::from_utf8(output.stderr).unwrap().trim_end(),
            format!("error: {message}"),
            "{header:?}"
        );
    }
}

#[test]
fn eof_without_shutdown_or_exit_returns_one() {
    let root = tempfile::tempdir().unwrap();
    let mut client = Client::start(root.path());
    client.initialize(root.path());
    drop(client.stdin.take());
    assert_eq!(client.child.wait().unwrap().code(), Some(1));
}

#[test]
fn diagnostics_use_utf16_and_clear_on_fix_save_and_close() {
    let root = tempfile::tempdir().unwrap();
    let mut client = Client::start(root.path());
    client.initialize(root.path());
    let uri = uri(&root.path().join("α space #.plumb"));
    let line = "claim order: ∀ x ∈ [0, 1], x ≤ x ";
    let bad = format!("{line}😀\r\n  by exact_rational\r\n");
    let diagnostic = client.open(&uri, &bad);
    let lexical = diagnostic
        .as_array()
        .unwrap()
        .iter()
        .find(|diagnostic| {
            diagnostic["code"] == "P0001" && diagnostic["message"].as_str().unwrap().contains('😀')
        })
        .unwrap();
    let column = line.encode_utf16().count();
    assert_eq!(lexical["source"], "plumb");
    assert_eq!(lexical["severity"], 1);
    assert_eq!(
        lexical["range"],
        json!({
            "start": {"line": 0, "character": column},
            "end": {"line": 0, "character": column + 2},
        })
    );

    client.change(&uri, 2, "def x: s = 1 m\r\n");
    let diagnostics = client.diagnostics(&uri, Some(2));
    assert!(
        diagnostics
            .as_array()
            .unwrap()
            .iter()
            .any(|d| d["code"] == "P0301"),
        "{diagnostics}"
    );
    client.change(&uri, 3, "def x: m = 1 m\r\n");
    assert_empty(client.diagnostics(&uri, Some(3)));

    client.change(
        &uri,
        4,
        "artifact absent: Axes from \"missing.json\" rows 1\n",
    );
    let warning = client.diagnostics(&uri, Some(4));
    assert!(
        warning
            .as_array()
            .unwrap()
            .iter()
            .any(|d| d["code"] == "P0403" && d["severity"] == 2),
        "{warning}"
    );
    client.notify(
        "textDocument/didSave",
        json!({"textDocument": {"uri": uri}, "text": "def x = 1\n"}),
    );
    assert_empty(client.diagnostics(&uri, Some(4)));
    client.notify(
        "textDocument/didClose",
        json!({"textDocument": {"uri": uri}}),
    );
    assert_empty(client.diagnostics(&uri, None));
    assert!(client.at("textDocument/hover", &uri, 0, 4).is_null());
    client.finish(true);
}

#[test]
fn math_completions_are_explicit_case_sensitive_utf16_edits() {
    let root = tempfile::tempdir().unwrap();
    let mut client = Client::start(root.path());
    let init = client.initialize(root.path());
    assert_eq!(
        init["capabilities"]["completionProvider"]["triggerCharacters"],
        json!(["\\"])
    );
    let uri = uri(&root.path().join("symbols.plumb"));
    let source = r#"def x = α + \Ome_m
def x = "🌌" + \th
def \
def ρ = \rho
def σ8 = 2 * \omega
role demo.x: s "α \th"
-- comment \alp
def x = prefix\alp
import lib.\alp
def x = alpha
def x = \omicron
def x = \\alp
def x = H_\alp
import lib (\rho)
import lib.in.\alp
claim t: 1 == 1 by lean theorem Demo.\alp
claim t: 1 == 1 by lean theorem Demo.t from lake "proj" module Demo.\alp
unit \Omega"#;
    client.open(&uri, source);
    let mut complete = |line, column| client.at("textDocument/completion", &uri, line, column);
    for (line, start, end, label, letter) in [
        (0, 12, 16, "\\Omega", "Ω"),
        (1, 15, 18, "\\theta", "θ"),
        (3, 8, 12, "\\rho", "ρ"),
        (4, 13, 19, "\\omega", "ω"),
        (12, 10, 14, "\\alpha", "α"),
        (13, 12, 16, "\\rho", "ρ"),
    ] {
        let items = complete(line, end);
        assert_eq!(items.as_array().unwrap().len(), 1, "{items}");
        assert_eq!(items[0]["label"], label);
        assert_eq!(
            items[0]["textEdit"],
            json!({
                "range": {
                    "start": {"line": line, "character": start},
                    "end": {"line": line, "character": end},
                },
                "newText": letter,
            })
        );
    }
    let all = complete(2, 5);
    let letters = plumb::syntax::lexer::MATH_LETTERS;
    assert_eq!(all.as_array().unwrap().len(), letters.len());
    for (index, &(name, letter)) in letters.iter().enumerate() {
        assert_eq!(all[index]["label"], format!("\\{name}"));
        assert_eq!(all[index]["textEdit"]["newText"], letter.to_string());
    }
    for (line, column) in [
        (5, 21),
        (6, 15),
        (7, 18),
        (8, 15),
        (9, 13),
        (10, 16),
        (11, 13),
    ] {
        assert_empty(complete(line, column));
    }
    for (line, text) in source.lines().enumerate().skip(14) {
        assert_empty(complete(line as u32, text.encode_utf16().count() as u32));
    }
    client.finish(true);
}

#[test]
fn greek_references_and_parameters_navigate_to_their_exact_spellings() {
    let root = tempfile::tempdir().unwrap();
    let mut client = Client::start(root.path());
    client.initialize(root.path());
    let uri = uri(&root.path().join("names.plumb"));
    let source = "def ρ(α, θ) = α + θ\r\ndef Ω_m = ρ(1, 2)\r\ndef σ8 = Ω_m\r\n";
    assert_empty(client.open(&uri, source));
    assert!(client.hover(&uri, 0, 18).contains("parameter θ"));
    assert!(client.hover(&uri, 1, 10).contains("def ρ(α:"));
    let def = client.at("textDocument/definition", &uri, 0, 14);
    assert_eq!(def["range"]["start"], json!({"line": 0, "character": 6}));
    let def = client.at("textDocument/definition", &uri, 2, 11);
    assert_eq!(
        def["range"],
        json!({
            "start": {"line": 1, "character": 4},
            "end": {"line": 1, "character": 7},
        })
    );
    client.change(&uri, 2, "def ρ = Ω_m + Ω");
    let diagnostics = client.diagnostics(&uri, Some(2));
    assert_eq!(diagnostics[0]["code"], "P0001");
    assert!(
        diagnostics[0]["message"]
            .as_str()
            .unwrap()
            .contains("U+2126")
    );
    assert_eq!(
        diagnostics[0]["range"],
        json!({
            "start": {"line": 0, "character": 14},
            "end": {"line": 0, "character": 15},
        })
    );
    client.finish(true);
}

#[test]
fn multipole_range_bindings_resolve_in_the_editor() {
    let root = tempfile::tempdir().unwrap();
    let mut client = Client::start(root.path());
    client.initialize(root.path());
    let uri = uri(&root.path().join("spectra.plumb"));
    let source = "theory proposal {\n  param tt(l in range(576, 580)) from camb.lensed_tt(0.674, 0.0224, 0.12, 3.044, 1.0146666666666666, 0.000644866570625114, 0.245, 2.1e-9, 0.965, 0.054, l, 1e-18)\n  def band = (tt(576) + tt(579)) / 2\n}\n";
    assert_empty(client.open(&uri, source));
    let hover = client.hover(&uri, 1, 9);
    assert!(hover.contains("param tt(l in range(576, 580))"), "{hover}");
    client.change(&uri, 2, &source.replace("580", "576"));
    let diagnostics = client.diagnostics(&uri, Some(2));
    assert_eq!(diagnostics.as_array().unwrap().len(), 1, "{diagnostics}");
    assert_eq!(diagnostics[0]["code"], "P0325");
    assert_eq!(
        diagnostics[0]["range"],
        json!({
            "start": {"line": 1, "character": 16},
            "end": {"line": 1, "character": 31},
        })
    );
    client.finish(true);
}

#[test]
fn automatic_methods_are_visible_in_hover_and_disappear_on_ambiguity() {
    let root = tempfile::tempdir().unwrap();
    let mut client = Client::start(root.path());
    client.initialize(root.path());
    let uri = uri(&root.path().join("methods.plumb"));
    let source = concat!(
        "claim identity: 1 == 1\n",
        "role demo.length: m\n",
        "measurement reading: demo.length = 5 +- 1 m\n",
        "theory fixed { predict demo.length = 6 m }\n",
        "compare point: reading ~ fixed accept chi2 <= 1\n",
    );
    assert_empty(client.open(&uri, source));
    assert!(
        client
            .hover(&uri, 0, 7)
            .contains("claim identity by exact_rational")
    );
    assert!(
        client
            .hover(&uri, 4, 9)
            .contains("compare point by gaussian_ldlt")
    );
    client.change(&uri, 2, &source.replace("1 == 1", "sqrt(1) == 1"));
    let diagnostics = client.diagnostics(&uri, Some(2));
    assert_eq!(diagnostics[0]["code"], "P0106", "{diagnostics}");
    let hover = client.hover(&uri, 0, 7);
    assert!(!hover.contains(" by "), "{hover}");
    client.finish(true);
}

#[test]
fn hover_and_definition_follow_aliases_overlays_and_embedded_std() {
    let root = tempfile::tempdir().unwrap();
    let workspace = root.path().join("workspace #Δ");
    fs::create_dir_all(workspace.join("lib")).unwrap();
    fs::write(workspace.join("plumb.lock"), "deliberately stale lock").unwrap();
    let helper = workspace.join("lib/lengths.plumb");
    fs::write(
        &helper,
        "role disk.travel: km \"Distance from disk.\"\ndef distance: km = 2 km\n",
    )
    .unwrap();
    let uri = uri(&workspace.join("model.plumb"));
    let helper_uri = self::uri(&helper);
    let helper_target = target_uri(&helper);
    let mut client = Client::start(root.path());
    client.initialize(&workspace);
    let text = concat!(
        "import lib.lengths (distance as length)\n",
        "import std.core (c as light_speed)\n",
        "role travel.distance: km \"Travelled distance.\"\n",
        "assumption math.simple: MathematicalPremise \"Simple premise.\"\n",
        "def local: km = length\n",
        "def speed: m/s = light_speed\n",
        "claim identity: local == local\n",
        "  by exact_rational\n",
    );
    assert_empty(client.open(&uri, text));
    for (line, col, expected) in [
        (2, 11, "Travelled distance."),
        (2, 22, "kilometre"),
        (2, 22, "`km = 1e3 m`. SI prefix kilo."),
        (3, 16, "Simple premise."),
        (3, 30, "assumption kind"),
        (4, 17, "def distance: km"),
        (5, 20, "299792458 m/s"),
        (7, 10, "exact rational"),
    ] {
        let answer = client.hover(&uri, line, col);
        assert!(
            answer.to_lowercase().contains(&expected.to_lowercase()),
            "{answer}"
        );
    }

    let local = client.at("textDocument/definition", &uri, 6, 17);
    assert_eq!(local["uri"], uri);
    assert_eq!(local["range"]["start"], json!({"line": 4, "character": 4}));
    let imported = client.at("textDocument/definition", &uri, 4, 18);
    assert_eq!(imported["uri"], helper_target);
    assert_eq!(
        imported["range"]["start"],
        json!({"line": 1, "character": 4})
    );
    assert_eq!(
        client.at("textDocument/definition", &uri, 0, 10)["uri"],
        helper_target
    );
    let std = client.at("textDocument/definition", &uri, 5, 20);
    let std_uri = std["uri"].as_str().unwrap();
    assert!(
        std_uri.contains("plumb-lsp-std-") && std_uri.ends_with("/std/core.plumb"),
        "{std}"
    );
    let cached_path = cached_file(std_uri);
    let cached_text = fs::read_to_string(&cached_path).unwrap();
    let convention = cached_text
        .lines()
        .position(|line| line.starts_with("convention c:"))
        .unwrap();
    assert_eq!(
        std["range"]["start"],
        json!({"line": convention, "character": 11})
    );
    assert!(fs::metadata(cached_path).unwrap().permissions().readonly());
    assert_eq!(
        client.at("textDocument/definition", &uri, 1, 13)["uri"],
        std_uri
    );

    assert_empty(client.open(&helper_uri, "\n\ndef distance: km = 3 km\n"));
    assert_empty(client.diagnostics(&uri, Some(1)));
    let imported = client.at("textDocument/definition", &uri, 4, 18);
    assert_eq!(
        imported["range"]["start"],
        json!({"line": 2, "character": 4})
    );
    client.change(&helper_uri, 2, "def distance: s = 3 s\n");
    assert_empty(client.diagnostics(&helper_uri, Some(2)));
    let diagnostics = client.diagnostics(&uri, Some(1));
    assert!(
        diagnostics
            .as_array()
            .unwrap()
            .iter()
            .any(|d| d["code"] == "P0301"),
        "{diagnostics}"
    );
    assert!(client.hover(&uri, 4, 18).contains("def distance: s"));
    client.notify(
        "textDocument/didClose",
        json!({"textDocument": {"uri": helper_uri}}),
    );
    assert_empty(client.diagnostics(&helper_uri, None));
    assert_empty(client.diagnostics(&uri, Some(1)));
    assert_eq!(
        client.at("textDocument/definition", &uri, 4, 18)["range"]["start"]["line"],
        1
    );
    client.finish(true);
}

#[test]
fn definition_follows_composed_theory_declarations() {
    let root = tempfile::tempdir().unwrap();
    let entry = uri(&root.path().join("composition.plumb"));
    let mut client = Client::start(root.path());
    client.initialize(root.path());
    let source = concat!(
        "assumption model.calibrated : CalibrationAndInstrument\n",
        "assumptions review = model.calibrated\n",
        "role demo.signal : Dimensionless\n",
        "mixin gain {\n",
        "  def amplitude = 1\n",
        "}\n",
        "theory parent {\n",
        "  include gain\n",
        "}\n",
        "theory host extends parent {\n",
        "  def response = amplitude\n",
        "  predict demo.signal = amplitude assuming review\n",
        "}\n",
        "measurement sample : demo.signal = 1 +- 1\n",
        "compare checked : sample ~ host assuming review by gaussian_ldlt\n",
    );
    assert_empty(client.open(&entry, source));
    for (line, reference, target_line, target_character) in [
        (7, "gain", 3, 6),
        (10, "amplitude", 4, 6),
        (11, "amplitude", 4, 6),
        (11, "review", 1, 12),
        (14, "review", 1, 12),
    ] {
        let character = source.lines().nth(line).unwrap().find(reference).unwrap() as u32;
        let location = client.at("textDocument/definition", &entry, line as u32, character);
        assert_eq!(location["uri"], entry, "{reference} on line {line}");
        assert_eq!(
            location["range"]["start"],
            json!({"line": target_line, "character": target_character}),
            "{reference} on line {line}"
        );
    }
    client.finish(true);
}

#[test]
fn hover_and_definition_use_explicit_overrides() {
    let root = tempfile::tempdir().unwrap();
    let entry = uri(&root.path().join("child.plumb"));
    let mut client = Client::start(root.path());
    client.initialize(root.path());
    let source = r#"role demo.signal : m
theory parent {
  param length in [0, 2] m
  def reading : m = length
  predict demo.signal = reading
}
theory child extends parent {
  override param length in [0, 1] m
  override def reading : m = length
  override predict demo.signal = reading
}
"#;
    assert_empty(client.open(&entry, source));
    for (line, reference, signature) in [
        (8, "length", "override param length: m"),
        (9, "reading", "override def reading: m"),
    ] {
        let character = source.lines().nth(line).unwrap().find(reference).unwrap() as u32;
        let hover = client.hover(&entry, line as u32, character);
        assert!(hover.contains(signature), "{hover}");
        let target = client.at("textDocument/definition", &entry, line as u32, character);
        assert_eq!(target["range"]["start"]["line"], line - 1);
    }
    client.finish(true);
}

#[test]
fn definition_resolves_withheld_assumptions_and_transitive_mixin_members() {
    let root = tempfile::tempdir().unwrap();
    let entry = uri(&root.path().join("composition.plumb"));
    let mut client = Client::start(root.path());
    client.initialize(root.path());
    let source = concat!(
        "assumption model.calibrated : CalibrationAndInstrument\n",
        "assumptions review = model.calibrated\n",
        "role demo.signal : Dimensionless\n",
        "mixin inner {\n",
        "  def amplitude = 1\n",
        "  predict readings { demo.signal = amplitude }\n",
        "}\n",
        "mixin outer {\n",
        "  include inner\n",
        "}\n",
        "theory parent { assume review }\n",
        "theory host extends parent { relax review\n",
        "  include outer\n",
        "  def review = amplitude\n",
        "}\n",
        "measurement sample : demo.signal = 1 +- 1\n",
        "compare checked : sample ~ host.readings by gaussian_ldlt\n",
        "def result = host.amplitude\n",
    );
    assert_empty(client.open(&entry, source));
    for (line, reference, target_line, target_character) in [
        (11, "review", 1, 12),
        (13, "amplitude", 4, 6),
        (16, "readings", 5, 10),
        (17, "amplitude", 4, 6),
    ] {
        let character = source.lines().nth(line).unwrap().find(reference).unwrap() as u32;
        let location = client.at("textDocument/definition", &entry, line as u32, character);
        assert_eq!(location["uri"], entry, "{reference} on line {line}");
        assert_eq!(
            location["range"]["start"],
            json!({"line": target_line, "character": target_character}),
            "{reference} on line {line}"
        );
    }
    client.finish(true);
}

#[test]
fn definition_distinguishes_mixin_grants_from_local_members() {
    let root = tempfile::tempdir().unwrap();
    let entry = uri(&root.path().join("composition.plumb"));
    let mut client = Client::start(root.path());
    client.initialize(root.path());
    let source = concat!(
        "assumption model.calibrated : CalibrationAndInstrument\n",
        "assumptions review = model.calibrated\n",
        "role demo.signal : Dimensionless\n",
        "mixin device {\n",
        "  def review = 1\n",
        "  assume review\n",
        "  predict readings assuming review { demo.signal = review }\n",
        "}\n",
        "theory host { include device }\n",
    );
    assert_empty(client.open(&entry, source));
    for (line, character, target_line, target_character) in
        [(5, 9, 1, 12), (6, 28, 1, 12), (6, 51, 4, 6)]
    {
        let location = client.at("textDocument/definition", &entry, line, character);
        assert_eq!(location["uri"], entry);
        assert_eq!(
            location["range"]["start"],
            json!({"line": target_line, "character": target_character}),
            "reference on line {line} at character {character}"
        );
    }
    client.finish(true);
}

#[test]
fn definition_prefers_workspace_parent_std_source() {
    let root = tempfile::tempdir().unwrap();
    let project = root.path().join("project");
    fs::create_dir_all(root.path().join("std")).unwrap();
    fs::create_dir(&project).unwrap();
    let core = root.path().join("std/core.plumb");
    fs::write(&core, "-- local std\n\nconvention c: m/s = 299792458 m/s\n").unwrap();
    let mut client = Client::start(&project);
    client.initialize(&project);
    let document = uri(&project.join("uses_core.plumb"));
    assert_empty(client.open(&document, "def speed: m/s = c\n"));
    let location = client.at("textDocument/definition", &document, 0, 17);
    assert_eq!(location["uri"], target_uri(&core));
    assert_eq!(
        location["range"]["start"],
        json!({"line": 2, "character": 11})
    );
    client.finish(true);
}

#[test]
fn incomplete_local_std_does_not_import_from_other_copies() {
    let root = tempfile::tempdir().unwrap();
    let project = root.path().join("project");
    fs::create_dir_all(project.join("std")).unwrap();
    fs::write(project.join("std/lock.json"), "{}").unwrap();
    fs::create_dir(root.path().join("std")).unwrap();
    fs::write(
        root.path().join("std/core.plumb"),
        "convention c: m/s = 1 m/s\n",
    )
    .unwrap();
    fs::write(root.path().join("std/outer.plumb"), "def x = 1\n").unwrap();

    let mut client = Client::start(&project);
    client.initialize(&project);
    let document = uri(&project.join("model.plumb"));
    let diagnostics = client.open(
        &document,
        "import std.outer (x)\nimport std.math.correlated_estimates (blue_variance)\n",
    );
    for (line, name) in [(0, "std.outer"), (1, "std.math.correlated_estimates")] {
        assert!(
            diagnostics.as_array().unwrap().iter().any(|d| {
                d["code"] == "P0122"
                    && d["range"]["start"]["line"] == line
                    && d["message"].as_str().unwrap().contains(name)
            }),
            "{diagnostics}"
        );
        assert!(
            client
                .at("textDocument/definition", &document, line, 10)
                .is_null()
        );
    }
    client.finish(true);
}

#[test]
fn unlocked_imports_start_at_the_document_parent() {
    let root = tempfile::tempdir().unwrap();
    let sub = root.path().join("sub");
    fs::create_dir(&sub).unwrap();
    fs::write(root.path().join("helper.plumb"), "def length: s = 1 s\n").unwrap();
    let helper = sub.join("helper.plumb");
    fs::write(&helper, "def length: m = 1 m\n").unwrap();

    let mut client = Client::start(root.path());
    client.initialize(root.path());
    let document = uri(&sub.join("model.plumb"));
    assert_empty(client.open(
        &document,
        "import helper (length)\ndef result: m = length\n",
    ));
    assert_eq!(
        client.at("textDocument/definition", &document, 1, 17)["uri"],
        target_uri(&helper)
    );
    client.finish(true);
}

#[test]
fn imports_discover_a_lock_above_the_opened_folder() {
    let root = tempfile::tempdir().unwrap();
    let sub = root.path().join("sub");
    fs::create_dir(&sub).unwrap();
    fs::create_dir(root.path().join("lib")).unwrap();
    let helper = root.path().join("lib/h.plumb");
    fs::write(&helper, "def length: m = 1 m\n").unwrap();
    let model = sub.join("m.plumb");
    let source = "import lib.h (length)\ndef result: m = length\n";
    fs::write(&model, source).unwrap();
    plumb::runner::lock_dir(root.path()).unwrap();

    let mut client = Client::start(&sub);
    client.initialize(&sub);
    let document = uri(&model);
    assert_empty(client.open(&document, source));
    assert_eq!(
        client.at("textDocument/definition", &document, 1, 17)["uri"],
        target_uri(&helper)
    );
    client.finish(true);
}

#[test]
fn save_without_text_refreshes_dependencies_and_keeps_the_buffer() {
    let root = tempfile::tempdir().unwrap();
    let helper = root.path().join("helper.plumb");
    fs::write(&helper, "def length: m = 1 m\n").unwrap();
    let model = root.path().join("model.plumb");
    fs::write(&model, "def disk_only = 1\n").unwrap();
    let mut client = Client::start(root.path());
    client.initialize(root.path());
    let document = uri(&model);
    assert_empty(client.open(
        &document,
        "import helper (length)\ndef result: m = length\n",
    ));

    fs::write(&helper, "def length: s = 1 s\n").unwrap();
    client.notify(
        "textDocument/didSave",
        json!({"textDocument": {"uri": document}}),
    );
    let diagnostics = client.diagnostics(&document, Some(1));
    assert!(
        diagnostics
            .as_array()
            .unwrap()
            .iter()
            .any(|d| d["code"] == "P0301"),
        "{diagnostics}"
    );
    assert!(client.hover(&document, 1, 17).contains("def length: s"));
    client.finish(true);
}

#[cfg(unix)]
#[test]
fn resolves_unsaved_import_through_a_workspace_alias() {
    let temp = tempfile::tempdir().unwrap();
    let real = temp.path().join("real");
    let alias = temp.path().join("alias");
    fs::create_dir(&real).unwrap();
    std::os::unix::fs::symlink(&real, &alias).unwrap();
    let entry = uri(&alias.join("consumer.plumb"));
    let helper = uri(&alias.join("new_directory/helper.plumb"));
    let mut client = Client::start(&real);
    client.initialize(&alias);
    assert_empty(client.open(&helper, "def imported = 1\n"));
    assert_empty(client.open(
        &entry,
        "import new_directory.helper (imported)\ndef result = imported\n",
    ));
    assert_eq!(
        client.at("textDocument/definition", &entry, 1, 15)["uri"],
        helper
    );
    client.finish(true);
}

#[test]
fn qualified_standard_symbols_follow_their_embedded_module() {
    let root = tempfile::tempdir().unwrap();
    let mut client = Client::start(root.path());
    client.initialize(root.path());
    let document = uri(&root.path().join("qualified.plumb"));
    assert_empty(client.open(
        &document,
        concat!(
            "import std.math.correlated_estimates (blue_variance)\n",
            "def variance = std.math.correlated_estimates.blue_variance(2, 2, 1)\n",
        ),
    ));
    let hover = client.hover(&document, 1, 48);
    assert!(hover.contains("def blue_variance"), "{hover}");
    let target = client.at("textDocument/definition", &document, 1, 48);
    let import = client.at("textDocument/definition", &document, 0, 20);
    assert_eq!(target["uri"], import["uri"]);
    assert!(
        target["uri"]
            .as_str()
            .unwrap()
            .ends_with("/std/math/correlated_estimates.plumb")
    );
    assert_eq!(target["range"]["start"]["character"], 4);
    assert_eq!(import["range"]["start"], json!({"line": 0, "character": 0}));
    client.finish(true);
}

#[test]
fn opening_a_cached_standard_module_uses_embedded_dependencies() {
    let root = tempfile::tempdir().unwrap();
    let mut client = Client::start(root.path());
    client.initialize(root.path());
    let document = uri(&root.path().join("timing.plumb"));
    assert_empty(client.open(
        &document,
        "import std.orbital.pulsar_timing\ndef speed: m/s = c\n",
    ));
    let core = client.at("textDocument/definition", &document, 1, 17);
    assert!(core["uri"].as_str().unwrap().ends_with("/std/core.plumb"));
    let timing = client.at("textDocument/definition", &document, 0, 20);
    let timing_uri = timing["uri"].as_str().unwrap();
    let timing_path = cached_file(timing_uri);
    let source = fs::read_to_string(&timing_path).unwrap();
    let imported = source
        .lines()
        .position(|line| line.starts_with("import std.orbital "))
        .unwrap();
    let cached_orbital = timing_path.parent().unwrap().with_extension("plumb");
    assert!(!cached_orbital.exists());

    assert_empty(client.open(timing_uri, &source));
    assert_eq!(
        client.at("textDocument/definition", timing_uri, imported as u32, 13)["uri"],
        uri(&cached_orbital)
    );
    client.finish(true);
}

#[test]
fn coordinate_signatures_are_visible_on_role_hover() {
    let root = tempfile::tempdir().unwrap();
    let uri = uri(&root.path().join("roles.plumb"));
    let mut client = Client::start(root.path());
    client.initialize(root.path());
    let source = "role lab.time: s\nrole lab.distance(t: lab.time): m \"Distance.\"\n";
    assert_empty(client.open(&uri, source));
    let hover = client.hover(&uri, 1, 11);
    assert!(
        hover.contains("role lab.distance(t: lab.time): m"),
        "{hover}"
    );
    assert!(hover.contains("Distance."), "{hover}");
    client.finish(true);
}

#[test]
fn document_symbols_are_hierarchical_and_formatting_is_safe() {
    let root = tempfile::tempdir().unwrap();
    let uri = uri(&root.path().join("outline.plumb"));
    let mut client = Client::start(root.path());
    client.initialize(root.path());
    let source = concat!(
        "roles lab {\n  distance: m \"Distance.\"\n}\n",
        "assumptions MathematicalPremise {\n  math.simple \"Simple premise.\"\n}\n",
        "theory T {\n  param x: m\n  def twice: m = 2 * x\n",
        "  predict distances {\n    lab.distance = twice\n  }\n}\n",
        "claim test: 1+1==2\n  by exact_rational\n",
        "scope referee {\n  check test\n  open other \"Another phenomenon.\"\n}\n",
    );
    assert_empty(client.open(&uri, source));
    let params =
        || json!({"textDocument": {"uri": uri}, "options": {"tabSize": 2, "insertSpaces": true}});
    let result = client.request("textDocument/documentSymbol", params());
    let outline = result["result"].as_array().unwrap();
    let names = |symbols: &Value| {
        symbols
            .as_array()
            .unwrap()
            .iter()
            .map(|s| s["name"].as_str().unwrap().to_owned())
            .collect::<Vec<_>>()
    };
    assert_eq!(
        names(&result["result"]),
        ["lab", "MathematicalPremise", "T", "test", "referee"]
    );
    assert_eq!(names(&outline[0]["children"]), ["lab.distance"]);
    assert_eq!(names(&outline[1]["children"]), ["math.simple"]);
    let theory = &outline[2];
    assert_eq!(theory["kind"], 5);
    assert_eq!(
        theory["selectionRange"],
        json!({
            "start": {"line": 6, "character": 7}, "end": {"line": 6, "character": 8}
        })
    );
    assert_eq!(names(&theory["children"]), ["x", "twice", "T.distances"]);
    assert_eq!(names(&theory["children"][2]["children"]), ["lab.distance"]);
    assert_eq!(names(&outline[4]["children"]), ["test", "other"]);
    assert_eq!(
        client.at("textDocument/definition", &uri, 8, 21)["range"]["start"]["line"],
        7
    );
    assert_eq!(
        client.at("textDocument/definition", &uri, 16, 10)["range"]["start"]["line"],
        13
    );

    let format = client.request("textDocument/formatting", params());
    let edits = format["result"].as_array().unwrap();
    assert_eq!(edits.len(), 1);
    let canonical = edits[0]["newText"].as_str().unwrap();
    assert!(canonical.contains("1 + 1 == 2"));
    assert_eq!(
        edits[0]["range"],
        json!({
            "start": {"line": 0, "character": 0}, "end": {"line": source.lines().count(), "character": 0}
        })
    );
    client.change(&uri, 2, canonical);
    assert_empty(client.diagnostics(&uri, Some(2)));
    assert_eq!(
        client.request("textDocument/formatting", params())["result"],
        json!([])
    );
    client.change(&uri, 3, "theory broken {\n  def x =");
    let bad = client.diagnostics(&uri, Some(3));
    assert!(!bad.as_array().unwrap().is_empty());
    assert_eq!(
        client.request("textDocument/formatting", params())["result"],
        json!([])
    );
    client.finish(true);
}

#[test]
fn formatting_crlf_uses_the_original_document_range() {
    let root = tempfile::tempdir().unwrap();
    let document = uri(&root.path().join("crlf.plumb"));
    let mut client = Client::start(root.path());
    client.initialize(root.path());
    assert_empty(client.open(&document, "def x=1+2\r\ndef y=x"));
    let params = || json!({"textDocument": {"uri": document}, "options": {"tabSize": 2, "insertSpaces": true}});
    let response = client.request("textDocument/formatting", params());
    assert_eq!(
        response["result"],
        json!([{
            "range": {
                "start": {"line": 0, "character": 0},
                "end": {"line": 1, "character": 7},
            },
            "newText": "def x = 1 + 2\n\ndef y = x\n",
        }])
    );
    client.change(
        &document,
        2,
        response["result"][0]["newText"].as_str().unwrap(),
    );
    assert_empty(client.diagnostics(&document, Some(2)));
    assert_eq!(
        client.request("textDocument/formatting", params())["result"],
        json!([])
    );
    client.finish(true);
}

#[test]
fn derived_units_follow_local_core_edits_in_diagnostics_formatting_and_hover() {
    let root = tempfile::tempdir().unwrap();
    let project = root.path().join("project");
    fs::create_dir(root.path().join("std")).unwrap();
    fs::create_dir(&project).unwrap();
    let core = root.path().join("std/core.plumb");
    let standard = include_str!("../../std/core.plumb");
    let extended = format!("{standard}\nunit furlong \"test length\": m = 201.168 m \"example\"\n");
    fs::write(&core, &extended).unwrap();
    let mut client = Client::start(&project);
    client.initialize(&project);
    let doc = uri(&project.join("model.plumb"));
    assert_empty(client.open(&doc, "def length:m=1 furlong\n"));
    let hover = client.hover(&doc, 0, 17);
    for part in ["test length", "201.168 m", "Length"] {
        assert!(hover.contains(part), "{hover}");
    }
    let edits = client.request(
        "textDocument/formatting",
        json!({
            "textDocument": {"uri": doc},
            "options": {"tabSize": 2, "insertSpaces": true}
        }),
    );
    assert_eq!(edits["result"][0]["newText"], "def length: m = 1 furlong\n");
    let core_uri = uri(&core);
    assert_empty(client.open(&core_uri, standard));
    let diagnostics = client.diagnostics(&doc, Some(1));
    assert!(
        diagnostics
            .as_array()
            .unwrap()
            .iter()
            .any(|d| d["code"] == "P0124"),
        "{diagnostics}"
    );
    client.change(&core_uri, 2, &extended);
    assert_empty(client.diagnostics(&doc, Some(1)));
    assert!(client.hover(&doc, 0, 17).contains("201.168 m"));
    client.finish(true);
}

#[test]
fn expression_holes_share_cli_context_and_hover_only_on_the_exact_utf16_token() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let path = root.join("draft.plumb");
    let document = uri(&path);
    let mut client = Client::start(root);
    client.initialize(root);
    let source = "-- draft\r\ndef trial(v:km):km= if \"💡\" == \"💡\" then ((?)) else v\r\n";
    fs::write(&path, source).unwrap();
    let result = super::cli(root, &["--json", "check", "draft.plumb"]);
    let cli: Value = serde_json::from_slice(&result.stdout).unwrap();
    let diagnostics = client.open(&document, source);
    assert_eq!(diagnostics.as_array().unwrap().len(), 1, "{diagnostics}");
    let d = &diagnostics[0];
    assert_eq!(d["code"], "P0304");
    assert_eq!(d["data"]["hole"], cli["diagnostics"][0]["hole"]);
    assert_eq!(d["data"]["hole"]["candidates"], json!(["v"]));
    let before = source.lines().nth(1).unwrap().split('?').next().unwrap();
    assert_eq!(cli["diagnostics"][0]["column"], before.chars().count() + 1);
    let pos = before.encode_utf16().count() as u32;
    assert_eq!(
        d["range"],
        json!({
            "start": {"line": 1, "character": pos}, "end": {"line": 1, "character": pos + 1}
        })
    );
    let hover = client.at("textDocument/hover", &document, 1, pos);
    assert_eq!(hover["range"], d["range"]);
    let text = hover["contents"]["value"].as_str().unwrap();
    assert!(
        text.contains("km") && text.contains("matching locals"),
        "{text}"
    );
    assert!(
        client
            .at("textDocument/hover", &document, 1, pos + 1)
            .is_null()
    );
    let edit = client.request(
        "textDocument/formatting",
        json!({"textDocument": {"uri": document}}),
    );
    assert!(edit["result"][0]["newText"].as_str().unwrap().contains('?'));

    let filled = source
        .replace('?', "v")
        .replace("\"💡\" == \"💡\"", "1234 == 1234");
    client.change(&document, 2, &filled);
    assert_empty(client.diagnostics(&document, Some(2)));
    assert!(!client.hover(&document, 1, pos).contains("matching locals"));

    let audit = "theory T { param x in [0, 1] predict gravity.ppn_gamma_minus_one = ? assuming regime.ppn_metric }\naudit T against std.gravity.cassini\n";
    client.change(&document, 3, audit);
    let diagnostics = client.diagnostics(&document, Some(3));
    assert_eq!(diagnostics.as_array().unwrap().len(), 1, "{diagnostics}");
    let hole = &diagnostics[0]["data"]["hole"];
    assert_eq!(hole["role"], "gravity.ppn_gamma_minus_one");
    assert_eq!(hole["expected_unit"], "Dimensionless");
    assert_eq!(hole["candidates"], json!(["x"]));
    client.change(&document, 4, &audit.replace('?', "x"));
    assert_empty(client.diagnostics(&document, Some(4)));

    let editing = "def dist(t:s, v:m/s) : m = ? * t\ndef unfinished = ? +\n";
    fs::write(&path, editing).unwrap();
    let out = super::cli(root, &["--json", "check", "draft.plumb"]);
    assert_eq!(out.status.code(), Some(2));
    let cli: Value = serde_json::from_slice(&out.stdout).unwrap();
    client.change(&document, 5, editing);
    let ds = client.diagnostics(&document, Some(5));
    assert_eq!(ds.as_array().unwrap().len(), 3, "{ds}");
    for i in [0, 1] {
        assert_eq!(ds[i]["code"], "P0304");
        assert_eq!(ds[i]["data"]["hole"], cli["diagnostics"][i]["hole"]);
    }
    assert_eq!(ds[0]["data"]["hole"]["candidates"], json!(["v"]));
    assert!(ds[1]["data"]["hole"]["expected_type"].is_null());
    assert_eq!(ds[2]["code"], "P0102");
    client.finish(true);
}

#[test]
fn expression_holes_use_the_same_implicit_locked_scope_in_cli_and_lsp() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let path = root.join("draft.plumb");
    let draft = "theory T { param t : s param v : m/s predict demo.length = ? * t }\naudit T against frozen\n";
    fs::write(&path, draft).unwrap();
    fs::write(
        root.join("referee.plumb"),
        "\
role demo.length : km
measurement obs : demo.length = 5 +- 1 km
scope frozen { check length : obs accept chi2 <= 4 }
",
    )
    .unwrap();
    plumb::runner::lock_dir(root).unwrap();
    let out = super::cli(root, &["--json", "audit", "draft.plumb"]);
    assert_eq!(out.status.code(), Some(2));
    let cli: Value = serde_json::from_slice(&out.stdout).unwrap();
    let hole = &cli["diagnostics"][0]["hole"];
    assert_eq!(hole["expected_unit"], "m/s", "{cli}");
    let mut client = Client::start(root);
    client.initialize(root);
    let diagnostics = client.open(&uri(&path), draft);
    assert_eq!(diagnostics.as_array().unwrap().len(), 1, "{diagnostics}");
    assert_eq!(&diagnostics[0]["data"]["hole"], hole);
}

#[test]
fn assumption_kind_hover_does_not_shadow_an_ordinary_name() {
    let root = tempfile::tempdir().unwrap();
    let uri = uri(&root.path().join("vocabulary.plumb"));
    let mut client = Client::start(root.path());
    client.initialize(root.path());
    let source = concat!(
        "assumptions regime { regime.valid }\n",
        "assumption p: calibration\n",
        "def regime = 2\n",
        "def calibration = regime\n",
        "role lab.ratio\n",
        "benchmark reference: lab.ratio { value calibration derived from benchmark.ref }\n",
    );
    assert_empty(client.open(&uri, source));
    for (line, col, expected) in [
        (0, 13, "`regime` — assumption kind"),
        (1, 16, "`calibration` — assumption kind"),
        (3, 20, "def regime"),
        (5, 42, "def calibration"),
        (5, 13, "benchmark reference"),
    ] {
        let hover = client.hover(&uri, line, col);
        assert!(hover.contains(expected), "{line}:{col} {hover}");
    }
    client.finish(true);
}
