use super::protocol::{Position, Range};
use super::symbols::{Symbol, outline};
use plumb_check::{elaborate, resolve_for_authoring};
use plumb_domain::ArtifactStore;
use plumb_evaluate::graph::check_cycles;
use plumb_syntax::ast::{ItemKind, Module};
use plumb_syntax::diag::{Diagnostic, HoleInfo, Severity};
use plumb_syntax::ir::ResolvedProgram;
use plumb_syntax::lexer::{Lexed, TokenKind, lex};
use plumb_syntax::parser::{Parse, format, parse};
use plumb_syntax::span::{SourceFile, Span};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, OnceLock};

pub(super) struct Document {
    pub source: SourceFile,
    pub parsed: Arc<Parse>,
    lines: Lines,
    lexed: OnceLock<Lexed>,
    symbols: OnceLock<Vec<Symbol>>,
}

impl Document {
    pub fn new(source: SourceFile, parsed: Option<Arc<Parse>>) -> Self {
        let parsed = parsed.unwrap_or_else(|| Arc::new(parse(&source)));
        Self {
            lines: Lines::new(&source.text),
            source,
            parsed,
            lexed: OnceLock::new(),
            symbols: OnceLock::new(),
        }
    }

    pub fn module(&self) -> &Module {
        &self.parsed.module
    }

    pub fn lexed(&self) -> &Lexed {
        self.lexed.get_or_init(|| lex(&self.source))
    }

    pub fn symbols(&self) -> &[Symbol] {
        self.symbols.get_or_init(|| outline(self))
    }

    pub fn clean(&self) -> bool {
        !has_errors(&self.parsed.diagnostics)
            && !self
                .module()
                .items
                .iter()
                .any(|item| matches!(item.kind, ItemKind::Error))
    }

    pub fn range(&self, span: Span) -> Range {
        Range {
            start: self.lines.position(&self.source, span.start),
            end: self.lines.position(&self.source, span.end),
        }
    }

    pub fn offset(&self, pos: Position) -> Option<u32> {
        self.lines.offset(&self.source.text, pos)
    }

    pub fn math_prefix(&self, pos: Position) -> Option<(&str, Range)> {
        let end = self.offset(pos)?;
        let text = &self.source.text;
        let before = text[..end as usize]
            .trim_end_matches(|ch: char| ch.is_ascii_alphabetic())
            .strip_suffix('\\')?;
        if before.ends_with(|ch: char| ch == '\\' || ch.is_alphanumeric())
            || text[end as usize..].starts_with(char::is_alphabetic)
        {
            return None;
        }
        let start = before.len() as u32;
        let tokens = &self.lexed().tokens;
        let index = tokens.partition_point(|token| token.span.start < start);
        // Only a bare backslash is its own token. Strings and comments absorb theirs.
        let slash = tokens.get(index)?;
        if slash.span.start != start || slash.kind != TokenKind::Unknown {
            return None;
        }
        // Walk back over the dotted prefix, including keywords used as path segments.
        let mut context = &tokens[..index];
        while let [rest @ .., segment, dot] = context
            && dot.kind == TokenKind::Dot
            && matches!(segment.kind, TokenKind::Ident | TokenKind::Kw(_))
        {
            context = rest;
        }
        if let Some(head) = context.last()
            && matches!(
                self.source.slice(head.span),
                "import" | "theorem" | "module" | "unit"
            )
        {
            return None;
        }
        let span = Span::new(self.source.id, start, end);
        Some((&text[before.len() + 1..end as usize], self.range(span)))
    }

    pub fn formatted(&self) -> Option<(Range, String)> {
        if !self.clean() {
            return None;
        }
        let formatted = format(self.module(), &self.source);
        (formatted != self.source.text).then(|| {
            let span = Span::new(self.source.id, 0, self.source.text.len() as u32);
            (self.range(span), formatted)
        })
    }
}

struct Lines {
    starts: Vec<usize>,
}

impl Lines {
    fn new(text: &str) -> Self {
        let mut starts = vec![0];
        let bytes = text.as_bytes();
        for (index, &byte) in bytes.iter().enumerate() {
            if byte == b'\n' || (byte == b'\r' && bytes.get(index + 1) != Some(&b'\n')) {
                starts.push(index + 1);
            }
        }
        Self { starts }
    }

    fn line_end(&self, text: &str, line: usize) -> usize {
        let end = self.starts.get(line + 1).copied().unwrap_or(text.len());
        self.starts[line]
            + text[self.starts[line]..end]
                .trim_end_matches(['\r', '\n'])
                .len()
    }

    fn position(&self, source: &SourceFile, offset: u32) -> Position {
        let offset = source.floor_boundary(offset);
        let line = self.starts.partition_point(|start| *start <= offset) - 1;
        let end = offset.min(self.line_end(&source.text, line));
        Position {
            line: line as u32,
            character: source.text[self.starts[line]..end].encode_utf16().count() as u32,
        }
    }

    fn offset(&self, text: &str, pos: Position) -> Option<u32> {
        let line = pos.line as usize;
        let start = *self.starts.get(line)?;
        let end = self.line_end(text, line);
        let mut column = 0;
        for (index, c) in text[start..end].char_indices() {
            if pos.character == column {
                return Some((start + index) as u32);
            }
            column += c.len_utf16() as u32;
            if pos.character < column {
                return None;
            }
        }
        Some(end as u32)
    }
}

pub(super) fn contains(span: Span, offset: u32) -> bool {
    span.start <= offset && offset < span.end
}

fn has_errors(diagnostics: &[Diagnostic]) -> bool {
    diagnostics
        .iter()
        .any(|diag| diag.severity == Severity::Error)
}

#[derive(Serialize)]
pub(super) struct EditorDiagnostic {
    range: Range,
    severity: u8,
    code: String,
    source: &'static str,
    message: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    data: Option<HoleData>,
}

#[derive(Serialize)]
struct HoleData {
    hole: Box<HoleInfo>,
    #[serde(skip)]
    span: Span,
}

impl EditorDiagnostic {
    pub fn new(doc: &Document, diagnostic: &Diagnostic, span: Span, mut message: String) -> Self {
        let data = diagnostic.hole.as_ref().map(|hole| {
            for help in &diagnostic.help {
                message.push('\n');
                message.push_str(help);
            }
            HoleData {
                hole: hole.clone(),
                span: diagnostic.primary.span,
            }
        });
        Self {
            range: doc.range(span),
            severity: match diagnostic.severity {
                Severity::Error => 1,
                Severity::Warning => 2,
            },
            code: diagnostic.code.as_str(),
            source: "plumb",
            message,
            data,
        }
    }

    pub fn hole_hover(&self, doc: &Document, offset: u32) -> Option<(Range, String)> {
        let span = self.data.as_ref()?.span;
        (span.file == doc.source.id && contains(span, offset))
            .then(|| (self.range, self.message.replace('\n', "\n\n")))
    }
}

pub(super) fn analyze(
    entry: &Document,
    entry_names: &BTreeSet<String>,
    imports: &BTreeMap<String, Arc<Document>>,
    store: &dyn ArtifactStore,
) -> (ResolvedProgram, Vec<Diagnostic>) {
    let mut diagnostics = entry.parsed.diagnostics.clone();
    let library = imports
        .iter()
        .map(|(name, doc)| {
            diagnostics.extend_from_slice(&doc.parsed.diagnostics);
            (name.clone(), doc.module().clone())
        })
        .collect();
    let clean = entry.clean() && imports.values().all(|doc| doc.clean());
    let (mut resolved, resolve_diags) = resolve_for_authoring(
        std::slice::from_ref(entry.module()),
        &library,
        entry_names,
        None,
    );
    diagnostics.extend(
        resolve_diags
            .into_iter()
            .filter(|d| clean || d.hole.is_some()),
    );
    if clean {
        if !has_errors(&diagnostics) {
            diagnostics.extend(check_cycles(&resolved));
        }
        if !has_errors(&diagnostics) {
            let sources = std::iter::once(entry)
                .chain(imports.values().map(Arc::as_ref))
                .map(|doc| doc.source.clone())
                .collect::<Vec<_>>();
            let (elaborated, type_diags) = elaborate(resolved, &sources, store);
            diagnostics.extend(type_diags);
            resolved = elaborated.resolved;
        }
    }
    diagnostics.sort_by_key(|diag| (diag.primary.span, diag.code));
    (resolved, diagnostics)
}
