use crate::check::ArtifactStore;
use crate::syntax::diag::Diagnostic;
use crate::syntax::ir::{ElaboratedProgram, ResolvedProgram};
use crate::syntax::span::SourceFile;
use std::collections::BTreeMap;

pub fn elaborate(
    resolved: ResolvedProgram,
    _sources: &[SourceFile],
    _store: &dyn ArtifactStore,
) -> (ElaboratedProgram, Vec<Diagnostic>) {
    (
        ElaboratedProgram {
            resolved,
            artifacts: BTreeMap::new(),
            observable_shapes: BTreeMap::new(),
            expectations: BTreeMap::new(),
            ir_sha256: String::new(),
            canonical_items: BTreeMap::new(),
        },
        Vec::new(),
    )
}
