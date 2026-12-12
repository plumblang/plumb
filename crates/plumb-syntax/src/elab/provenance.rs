use super::{artifact_from_std, artifact_pin, error, sha256_hex};
use crate::diag::{Code, Diagnostic};
use crate::ir::{LoadedArtifact, ResolvedProgram};
use crate::span::{SourceFile, Span};
use plumb_domain::{ArtifactProvenance, ArtifactStore};
use std::collections::BTreeMap;

fn conflict(span: Span, name: &str) -> Diagnostic {
    error(
        Code::ArtifactHashMismatch,
        span,
        format!("conflicting provenance for the same file as `{name}`"),
        "use one consistent producer and input list for identical artifact bytes",
    )
}

pub(super) fn bind(
    program: &mut ResolvedProgram,
    sources: &[SourceFile],
    store: &dyn ArtifactStore,
    loaded: &BTreeMap<String, LoadedArtifact>,
    diags: &mut Vec<Diagnostic>,
) -> BTreeMap<String, ArtifactProvenance> {
    // A selective import may retain a second view but leave the producer declaration private.
    // Keep the two path namespaces separate when looking up supplied files.
    let mut private = BTreeMap::new();
    for (std, path, record) in std::mem::take(&mut program.selection_provenance) {
        if let Some(sha) = artifact_pin(store, std, &path) {
            private
                .entry((std, sha))
                .or_insert_with(Vec::new)
                .push(record);
        }
    }
    let mut records = BTreeMap::new();
    for (name, art) in &mut program.artifacts {
        if private.is_empty() && art.provenance.is_none() {
            continue;
        }
        let std = program
            .symbol_origins
            .get(name)
            .is_some_and(|(module, _)| artifact_from_std(module, art, sources));
        if let Some((path, _)) = &art.from
            && let Some(pin) = artifact_pin(store, std, &path.value)
            && let Some(views) = private.get(&(std, pin))
        {
            for view in views {
                if art.provenance.get_or_insert_with(|| view.clone()) != view {
                    diags.push(conflict(art.span, name));
                }
            }
        }
        let Some(record) = &art.provenance else {
            continue;
        };
        let Some(sha) = loaded.get(name).and_then(LoadedArtifact::file_sha256) else {
            diags.push(error(
                Code::HashHole,
                art.span,
                format!("missing verified output for provenance of `{name}`"),
                "supply the reduced file and its exact bytes",
            ));
            continue;
        };
        if let Some(previous) = records.insert(sha.to_owned(), record.clone())
            && previous != *record
        {
            diags.push(conflict(art.span, name));
        }
        for file in record.files().filter(|file| file.supplied) {
            let pin = artifact_pin(store, std, &file.path);
            if pin != Some(&file.sha256)
                || store.bytes(&file.sha256).is_none_or(|bytes| {
                    !store.digest_verified(&file.sha256) && sha256_hex(bytes) != file.sha256
                })
            {
                diags.push(error(
                    Code::ArtifactHashMismatch,
                    art.span,
                    format!("missing or mismatched provenance file `{}` for `{name}`, expected SHA-256 {}", file.path, file.sha256),
                    "supply the exact producer and input files declared with `from`",
                ));
            }
        }
    }
    records
}
