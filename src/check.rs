use crate::domain::{CoverageMatrix, Finding};
use crate::syntax::diag::Diagnostic;
use crate::syntax::span::SourceFile;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

pub trait ArtifactStore {
    fn bytes(&self, sha256: &str) -> Option<&[u8]>;
}

#[derive(Debug, Clone, Default)]
pub struct MemoryStore {
    blobs: BTreeMap<String, Vec<u8>>,
}

impl MemoryStore {
    pub fn insert(&mut self, sha256: impl Into<String>, bytes: Vec<u8>) {
        self.blobs.insert(sha256.into(), bytes);
    }
}

impl ArtifactStore for MemoryStore {
    fn bytes(&self, sha256: &str) -> Option<&[u8]> {
        self.blobs.get(sha256).map(Vec::as_slice)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Report {
    pub diagnostics: Vec<Diagnostic>,
    pub findings: BTreeMap<String, Finding>,
    pub expectations: BTreeMap<String, bool>,
    pub coverage: CoverageMatrix,
    pub ir_sha256: String,
}

pub fn check(sources: &[SourceFile], _store: &dyn ArtifactStore) -> Report {
    let mut diagnostics = Vec::new();
    for src in sources {
        let parsed = crate::syntax::parser::parse(src);
        diagnostics.extend(parsed.diagnostics);
    }
    Report {
        diagnostics,
        findings: BTreeMap::new(),
        expectations: BTreeMap::new(),
        coverage: CoverageMatrix::default(),
        ir_sha256: String::new(),
    }
}
