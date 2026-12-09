//! Artifact bytes, digests, validations and FITS decodings a long-lived worker keeps between
//! loads. Every load still reads every artifact file in full and compares it byte for byte with
//! the bytes last read at that path; only identical bytes reuse their digest and decodings.

use super::{ArtifactFormats, DecodedFits, LoaderError, io_at};
use crate::evidence::sha256_hex;
use plumb_domain::data::fits;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::File;
use std::io::{self, Read};
use std::path::{Path, PathBuf};
use std::sync::Arc;

const CHUNK: usize = 64 * 1024;

/// Artifact loading activity of a worker, reported outside receipts and `--json` payloads.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ArtifactStats {
    /// Artifact files read.
    pub read: usize,
    /// Files whose bytes matched the bytes last read there, so their digest was reused.
    pub reused: usize,
    /// Files hashed because their bytes were new or changed.
    pub hashed: usize,
    /// FITS decodings made because none was held for the digest and selection.
    pub decoded: usize,
}

impl ArtifactStats {
    pub fn since(self, before: ArtifactStats) -> ArtifactStats {
        ArtifactStats {
            read: self.read - before.read,
            reused: self.reused - before.reused,
            hashed: self.hashed - before.hashed,
            decoded: self.decoded - before.decoded,
        }
    }
}

struct Held {
    bytes: Arc<[u8]>,
    /// Bytes held for this digest, counting its decodings.
    size: usize,
    used: u64,
}

/// Held within a byte budget; the least recently used digest goes first.
pub struct ArtifactMemo {
    budget: usize,
    size: usize,
    clock: u64,
    paths: BTreeMap<PathBuf, String>,
    held: BTreeMap<String, Held>,
    validated: BTreeSet<(String, ArtifactFormats)>,
    fits: BTreeMap<(String, fits::Config), (fits::Data, usize)>,
    chunk: Vec<u8>,
    pub stats: ArtifactStats,
}

impl ArtifactMemo {
    pub const DEFAULT_BUDGET: usize = 512 << 20;

    pub fn new(budget: usize) -> Self {
        Self {
            budget,
            size: 0,
            clock: 0,
            paths: BTreeMap::new(),
            held: BTreeMap::new(),
            validated: BTreeSet::new(),
            fits: BTreeMap::new(),
            chunk: Vec::new(),
            stats: ArtifactStats::default(),
        }
    }

    pub fn clear(&mut self) {
        let stats = self.stats;
        *self = Self::new(self.budget);
        self.stats = stats;
    }

    /// Reads `path` in full and returns its bytes with their SHA-256.
    pub(super) fn read(&mut self, path: &Path) -> Result<(Arc<[u8]>, String), LoaderError> {
        let mut file = io_at(path, File::open(path))?;
        self.stats.read += 1;
        self.clock += 1;
        let last = self
            .paths
            .get(path)
            .and_then(|digest| Some((digest.clone(), Arc::clone(&self.held.get(digest)?.bytes))));
        let mut owned = Vec::new();
        if let Some((digest, bytes)) = last {
            self.chunk.resize(CHUNK, 0);
            let mut matched = 0;
            loop {
                let n = io_at(path, read_some(&mut file, &mut self.chunk))?;
                if n == 0 && matched == bytes.len() {
                    self.stats.reused += 1;
                    self.held.get_mut(&digest).expect("held above").used = self.clock;
                    return Ok((bytes, digest));
                }
                let read = &self.chunk[..n];
                if n == 0 || bytes.get(matched..matched + n) != Some(read) {
                    owned.extend_from_slice(&bytes[..matched]);
                    owned.extend_from_slice(read);
                    break;
                }
                matched += n;
            }
        }
        io_at(path, file.read_to_end(&mut owned))?;
        let bytes: Arc<[u8]> = owned.into();
        let digest = sha256_hex(&bytes);
        self.stats.hashed += 1;
        self.remember(path, &digest, &bytes);
        Ok((bytes, digest))
    }

    fn remember(&mut self, path: &Path, digest: &str, bytes: &Arc<[u8]>) {
        let previous = self.paths.remove(path);
        if bytes.len() <= self.budget {
            self.paths.insert(path.to_path_buf(), digest.to_owned());
            if !self.held.contains_key(digest) {
                self.size += bytes.len();
            }
            self.held
                .entry(digest.to_owned())
                .or_insert_with(|| Held {
                    bytes: Arc::clone(bytes),
                    size: bytes.len(),
                    used: 0,
                })
                .used = self.clock;
        }
        if let Some(previous) = previous
            && previous != digest
            && !self.paths.values().any(|d| *d == previous)
        {
            self.forget(&previous);
        }
        self.evict();
    }

    /// Whether the bytes of `digest` already decoded under every one of `formats`.
    pub(super) fn validated(&self, digest: &str, formats: &ArtifactFormats) -> bool {
        self.validated
            .contains(&(digest.to_owned(), formats.clone()))
    }

    pub(super) fn fits(&self, digest: &str, cfg: &fits::Config) -> Option<(fits::Data, usize)> {
        self.fits.get(&(digest.to_owned(), cfg.clone())).cloned()
    }

    /// Records that the bytes of a held `digest` decode under `formats`, keeping the FITS
    /// decodings.
    pub(super) fn keep(
        &mut self,
        digest: &str,
        formats: &ArtifactFormats,
        decoded: &[DecodedFits],
    ) {
        let Some(held) = self.held.get_mut(digest) else {
            return;
        };
        for (cfg, data) in decoded {
            if let std::collections::btree_map::Entry::Vacant(slot) =
                self.fits.entry((digest.to_owned(), cfg.clone()))
            {
                let size = decoded_size(&data.0);
                held.size += size;
                self.size += size;
                slot.insert(data.clone());
            }
        }
        self.validated.insert((digest.to_owned(), formats.clone()));
        self.evict();
    }

    fn evict(&mut self) {
        while self.size > self.budget {
            let Some(oldest) = self
                .held
                .iter()
                .min_by_key(|(_, held)| held.used)
                .map(|(digest, _)| digest.clone())
            else {
                return;
            };
            self.paths.retain(|_, digest| *digest != oldest);
            self.forget(&oldest);
        }
    }

    fn forget(&mut self, digest: &str) {
        if let Some(held) = self.held.remove(digest) {
            self.size -= held.size;
        }
        self.validated.retain(|(d, _)| d != digest);
        self.fits.retain(|(d, _), _| d != digest);
    }
}

fn read_some(file: &mut File, chunk: &mut [u8]) -> io::Result<usize> {
    loop {
        match file.read(chunk) {
            Err(error) if error.kind() == io::ErrorKind::Interrupted => {}
            result => return result,
        }
    }
}

fn decoded_size(data: &fits::Data) -> usize {
    match data {
        fits::Data::Dense(dense) => dense.data.len() * size_of::<f64>(),
        fits::Data::Table(table, text) => {
            let strings = |s: &[String]| s.iter().map(String::len).sum::<usize>();
            strings(&table.header)
                + table.rows.iter().map(|row| strings(row)).sum::<usize>()
                + strings(&table.labels)
                + strings(&table.objects)
                + text.iter().map(String::len).sum::<usize>()
        }
    }
}
