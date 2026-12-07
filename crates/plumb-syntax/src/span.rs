use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct FileId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Span {
    pub file: FileId,
    pub start: u32,
    pub end: u32,
}

impl Span {
    pub fn new(file: FileId, start: u32, end: u32) -> Self {
        Self { file, start, end }
    }

    pub fn merge(self, other: Span) -> Span {
        Span {
            file: self.file,
            start: self.start.min(other.start),
            end: self.end.max(other.end),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Spanned<T> {
    pub node: T,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceFile {
    pub id: FileId,
    pub name: String,
    pub text: String,
    /// The dotted module path the loader verified for this file: a workspace module, or a `std.*`
    /// module only for a file of the embedded or deliberately selected standard library. Private so
    /// that only `verified_as` can grant it.
    module: Option<String>,
    line_starts: Vec<u32>,
}

impl SourceFile {
    pub fn new(name: impl Into<String>, text: impl Into<String>) -> Self {
        Self::with_id(FileId(0), name, text)
    }

    pub fn with_id(id: FileId, name: impl Into<String>, text: impl Into<String>) -> Self {
        let text = text.into();
        let mut line_starts = vec![0u32];
        for (idx, b) in text.bytes().enumerate() {
            if b == b'\n' || (b == b'\r' && text.as_bytes().get(idx + 1) != Some(&b'\n')) {
                line_starts.push((idx + 1) as u32);
            }
        }
        Self {
            id,
            name: name.into(),
            text,
            module: None,
            line_starts,
        }
    }

    /// Records that this file is the verified source of `module`. A `std.*` module lets the
    /// file's claims discharge standard library premises, so only the loader, `plumb validate` and
    /// the language server call this, after checking the file against its lock pin and location.
    #[doc(hidden)]
    pub fn verified_as(mut self, module: impl Into<String>) -> Self {
        self.module = Some(module.into());
        self
    }

    /// The module path recorded by `verified_as`.
    pub fn module(&self) -> Option<&str> {
        self.module.as_deref()
    }

    /// Whether the loader marked this file as a standard library module. Never inferred from its
    /// name or path.
    pub fn is_std(&self) -> bool {
        self.module
            .as_deref()
            .is_some_and(plumb_stdlib::is_std_module)
    }

    pub fn line_col(&self, offset: u32) -> (u32, u32) {
        let clamped = self.floor_boundary(offset);
        let idx = self
            .line_starts
            .partition_point(|&start| start as usize <= clamped)
            - 1;
        let line_start = self.floor_boundary(self.line_starts[idx]);
        let col = self.text[line_start..clamped].chars().count() as u32 + 1;
        ((idx + 1) as u32, col)
    }

    pub fn floor_boundary(&self, offset: u32) -> usize {
        let mut offset = (offset as usize).min(self.text.len());
        while !self.text.is_char_boundary(offset) {
            offset -= 1;
        }
        offset
    }

    #[doc(hidden)]
    pub fn slice(&self, span: Span) -> &str {
        self.text
            .get(span.start as usize..span.end as usize)
            .unwrap_or_default()
    }

    pub fn line_text(&self, line_1based: u32) -> &str {
        let idx = line_1based.saturating_sub(1) as usize;
        if line_1based == 0 || idx >= self.line_starts.len() {
            return "";
        }
        let start = self.floor_boundary(self.line_starts[idx]);
        let end = self
            .line_starts
            .get(idx + 1)
            .map_or(self.text.len(), |&offset| self.floor_boundary(offset));
        self.text[start..end].trim_end_matches(['\r', '\n'])
    }
}
