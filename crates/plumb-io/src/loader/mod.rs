use crate::evidence::sha256_hex;
use plumb_check::{MemoryStore, ParseCache};
use plumb_domain::data::fits;
use plumb_domain::json::{StrictJsonError, parse_json_strict};
use plumb_domain::{ArtifactStore, ProvenanceFile};
use plumb_stdlib::{
    EMBEDDED_STD, EMBEDDED_STD_LOCK, STD_ARTIFACT_PREFIX, STD_ARTIFACT_SEAL,
    STD_FILE_ID_BASE as STD_FILE_ID, is_std_module, is_std_source_path,
};
use plumb_syntax::ast::{ItemKind, Module, Pin, Type};
use plumb_syntax::ir::{
    ArtifactKind, ArtifactOptions, AxesArtifact, MatrixArtifact, TableArtifact,
};
use plumb_syntax::lexer::Kw;
use plumb_syntax::parser::{Parse, UnitSymbols};
use plumb_syntax::resolve::std_modules;
use plumb_syntax::span::{FileId, SourceFile};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, Write};
use std::path::{MAIN_SEPARATOR, Path, PathBuf};
use std::sync::{Arc, OnceLock, RwLock};
use thiserror::Error;

mod artifacts;
pub mod data;
pub mod discovery;
pub mod library;
pub use artifacts::{ArtifactMemo, ArtifactStats};
pub use data::{
    DEFAULT_DATA_MIRROR, DataCleanReport, DataConfig, DataFetchReport, DataMirror, DataPathReport,
    data_clean, data_fetch, data_path,
};

#[doc(hidden)]
pub const LOCK_SCHEMA: &str = "plumb.lock/v1";
#[doc(hidden)]
pub const STD_LOCK: &str = "lock.json";
#[doc(hidden)]
pub const WORKSPACE_LOCK: &str = "plumb.lock";

plumb_domain::json_object! {
    pub struct Lockfile {
        pub schema_version: String,
        pub modules: BTreeMap<String, LockedModule>,
        #[serde(default)]
        pub artifacts: BTreeMap<String, LockedArtifact>,
    }
}

plumb_domain::json_object! {
    pub struct LockedModule {
        pub path: String,
        pub sha256: String,
        pub byte_length: u64,
        pub revision: u32,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub supersedes: Option<u32>,
        #[serde(default)]
        pub imports: Vec<String>,
        #[serde(default)]
        pub artifacts: Vec<String>,
    }
}

plumb_domain::json_object! {
    pub struct LockedArtifact {
        pub path: String,
        pub sha256: String,
        pub byte_length: u64,
        /// Derived from standard-library axis manifests for offline source discovery.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub axis_roles: Option<Vec<String>>,
    }
}

#[derive(Debug, Clone)]
pub struct VerifiedLibrary {
    #[doc(hidden)]
    pub parses: ParseCache,
    pub lockfile: Lockfile,
    pub(crate) lock_bytes: Vec<u8>,
    pub lock_sha256: String,
    pub modules: BTreeMap<String, SourceFile>,
    pub store: MemoryStore,
}

#[derive(Debug, Clone)]
pub struct LoadedProgram {
    #[doc(hidden)]
    pub parses: ParseCache,
    pub workspace_root: PathBuf,
    /// Only present when the loader enforced this exact workspace lock.
    pub workspace_lock_sha256: Option<String>,
    pub entry_file: SourceFile,
    /// An import of the entry file shares its FileId(0).
    pub modules: BTreeMap<String, SourceFile>,
    pub store: MemoryStore,
    /// SHA-256 of the exact standard-library lockfile bytes.
    pub std_lock_sha256: String,
    pub inputs_sha256: String,
}

#[derive(Debug, Error)]
pub enum LoaderError {
    #[error("I/O error at `{path}`: {source}")]
    Io {
        path: PathBuf,
        #[source]
        source: io::Error,
    },
    #[error(transparent)]
    StrictJson(#[from] StrictJsonError),
    #[error("unsupported lockfile schema `{0}`; expected {LOCK_SCHEMA}")]
    SchemaVersion(String),
    #[error("invalid embedded std lock: {0}")]
    EmbeddedStdLock(String),
    #[error("library: {0}")]
    Library(String),
    #[error("invalid path `{0}`")]
    InvalidPath(PathBuf),
    #[error("source `{path}` is not valid UTF-8: {source}")]
    InvalidUtf8 {
        path: PathBuf,
        #[source]
        source: std::string::FromUtf8Error,
    },
    #[error("module `{path}` does not match its lockfile pin (expected {expected}, got {actual})")]
    ModuleHashMismatch {
        path: PathBuf,
        expected: String,
        actual: String,
    },
    #[error(
        "artifact `{path}` does not match its lockfile pin (expected {expected}, got {actual})"
    )]
    ArtifactHashMismatch {
        path: PathBuf,
        expected: String,
        actual: String,
    },
    #[error("data file `{0}` does not exist")]
    MissingDataFile(PathBuf),
    #[error("P0404 invalid data artifact `{path}`: {detail}")]
    InvalidDataArtifact { path: PathBuf, detail: String },
    #[error("module `{0}` is not pinned in the lockfile")]
    UnpinnedModule(PathBuf),
    #[error("unknown import `{name}`.{help}")]
    UnknownStdImport { name: String, help: String },
    #[error("more than one module pins `{0}`")]
    DuplicateModulePath(PathBuf),
    #[error("module `{module}` references unlocked artifact `{artifact}`")]
    UnpinnedArtifact { module: String, artifact: String },
    #[error("missing required standard-library lockfile `{0}`")]
    MissingStdLock(PathBuf),
    #[error("missing required workspace lockfile `{0}`")]
    MissingWorkspaceLock(PathBuf),
    #[error("could not verify local referee scope `{scope}`: {source}")]
    LocalReferee {
        scope: String,
        root: PathBuf,
        #[source]
        source: Box<LoaderError>,
    },
    #[error("no workspace module declares scope `{0}`")]
    MissingLocalScope(String),
    #[error(
        "unknown standard-library scope `{0}`; run `plumb list scopes` to see available scopes"
    )]
    UnknownStdScope(String),
    #[error("missing referee dependency `{0}`: the referee imports its own candidate entry")]
    RefereeImportsCandidate(String),
    #[error("standard-library module `{module}` cannot depend on workspace module `{import}`")]
    StdWorkspaceImport { module: String, import: String },
    #[error("workspace module `{0}` uses the reserved standard-library namespace")]
    ReservedStdModule(String),
    #[error("lockfile `{0}` is out of date")]
    LockfileOutOfDate(PathBuf),
    #[error("too many modules for the reserved file ID ranges")]
    TooManyModules,
    #[error("invalid data mirror `{mirror}`: {detail}")]
    DataMirror { mirror: String, detail: String },
    #[error("offline mode cannot fetch missing standard-library data ({count} missing):\n  {list}\nhelp: run `{fetch_command}` when online, or point `PLUMB_DATA_MIRROR=file:///...` at a local mirror.", count = missing.len(), list = missing.join("\n  "))]
    OfflineMissingData {
        missing: Vec<String>,
        fetch_command: String,
    },
    #[error("failed to fetch standard-library data `{path}` ({sha256}): {detail}")]
    DataFetch {
        path: String,
        sha256: String,
        detail: String,
    },
    #[error(
        "downloaded standard-library data `{path}` failed integrity verification (expected {expected}, got {actual})"
    )]
    DataIntegrity {
        path: String,
        expected: String,
        actual: String,
    },
}

impl LoaderError {
    pub fn is_lock_error(&self) -> bool {
        matches!(
            self,
            Self::ModuleHashMismatch { .. }
                | Self::ArtifactHashMismatch { .. }
                | Self::UnpinnedModule(_)
                | Self::UnpinnedArtifact { .. }
                | Self::MissingStdLock(_)
                | Self::MissingWorkspaceLock(_)
                | Self::LockfileOutOfDate(_)
        )
    }

    pub fn exit_code(&self) -> i32 {
        match self {
            Self::Io { source, .. }
                if !matches!(
                    source.kind(),
                    io::ErrorKind::NotFound | io::ErrorKind::NotADirectory
                ) =>
            {
                3
            }
            Self::DataFetch { .. } => 3,
            _ => 2,
        }
    }
}

pub fn embedded_std_lock_sha256() -> &'static str {
    static DIGEST: OnceLock<String> = OnceLock::new();
    DIGEST.get_or_init(|| sha256_hex(EMBEDDED_STD_LOCK.as_bytes()))
}

/// Every module's pinned digest, which equals the SHA-256 of its text once the pins are verified.
fn module_digests(lock: &Lockfile) -> BTreeMap<String, String> {
    lock.modules
        .iter()
        .map(|(name, pin)| (name.clone(), pin.sha256.clone()))
        .collect()
}

#[doc(hidden)]
pub fn verify_embedded_std_lock() -> Result<Lockfile, LoaderError> {
    let lock: Lockfile = parse_json_strict(EMBEDDED_STD_LOCK.as_bytes(), "embedded std lock")
        .map_err(|e| LoaderError::EmbeddedStdLock(e.to_string()))?;
    if lock.schema_version != LOCK_SCHEMA || lock.modules.len() != EMBEDDED_STD.len() {
        return Err(LoaderError::EmbeddedStdLock(
            "schema or pin set mismatch".into(),
        ));
    }
    for &(name, path, text) in EMBEDDED_STD {
        let Some(pin) = lock.modules.get(name) else {
            return Err(LoaderError::EmbeddedStdLock(name.into()));
        };
        if Some(pin.path.as_str()) != path.strip_prefix("std/")
            || pin.byte_length != text.len() as u64
            || pin.sha256 != sha256_hex(text.as_bytes())
        {
            return Err(LoaderError::EmbeddedStdLock(name.into()));
        }
        for artifact in &pin.artifacts {
            if !lock.artifacts.contains_key(artifact) {
                return Err(LoaderError::EmbeddedStdLock(artifact.clone()));
            }
        }
    }
    for (key, pin) in &lock.artifacts {
        let valid_sha = pin.sha256.len() == 64
            && pin
                .sha256
                .bytes()
                .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'));
        if pin.path != *key || !valid_sha || validate_relative(&pin.path).is_err() {
            return Err(LoaderError::EmbeddedStdLock(key.clone()));
        }
    }
    Ok(lock)
}

#[derive(Default)]
struct LoadedStdData {
    /// Verified artifact bytes by SHA-256.
    blobs: BTreeMap<String, Arc<[u8]>>,
    /// Artifact paths validated under their declared formats.
    validated: BTreeSet<String>,
    /// Decoded FITS tables/matrices by SHA-256, shared across loads in this process.
    fits: BTreeMap<String, Vec<DecodedFits>>,
}

/// The compiled-in `std/` bundle: `.plumb` modules and `std/lock.json` are embedded, while
/// raw `std/data/` artifacts are fetched and verified lazily against `std/lock.json`.
#[doc(hidden)]
pub struct EmbeddedStd {
    pub lock: Lockfile,
    pub lock_sha256: String,
    pub modules: BTreeMap<String, SourceFile>,
    module_sha256: BTreeMap<String, String>,
    pub parses: ParseCache,
    /// Pins every std artifact path to its lockfile SHA-256 without loading bytes eagerly.
    pub store: MemoryStore,
    artifact_kinds: OnceLock<Option<BTreeMap<String, ArtifactFormats>>>,
    loaded: RwLock<LoadedStdData>,
}

/// What full verification of the embedded standard library establishes beyond its pins, which
/// a seal records for later processes of the same build.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StdFacts {
    /// Every scope a std module declares.
    pub scopes: BTreeSet<String>,
}

impl EmbeddedStd {
    fn new() -> Result<Self, LoaderError> {
        let lock: Lockfile = parse_json_strict(EMBEDDED_STD_LOCK.as_bytes(), "embedded std lock")
            .map_err(|e| LoaderError::EmbeddedStdLock(e.to_string()))?;
        let mut store = MemoryStore::default();
        store.pin_path(STD_ARTIFACT_SEAL, "");
        for pin in lock.artifacts.values() {
            store.pin_path(
                format!("{STD_ARTIFACT_PREFIX}{}", pin.path),
                pin.sha256.clone(),
            );
        }
        Ok(Self {
            lock_sha256: embedded_std_lock_sha256().to_owned(),
            module_sha256: module_digests(&lock),
            lock,
            modules: std_modules(),
            parses: ParseCache::default(),
            store,
            artifact_kinds: OnceLock::new(),
            loaded: RwLock::new(LoadedStdData::default()),
        })
    }

    /// Hashes every embedded `.plumb` module pin, parses every module, rejects a std module
    /// importing a workspace module, and collects declared scopes and artifact formats.
    fn verify(&self) -> Result<StdFacts, LoaderError> {
        verify_embedded_std_lock()?;
        parse_in_parallel(self.modules.values());
        let root = Path::new("std");
        let mut parses = ParseCache::default();
        let mut kinds = BTreeMap::new();
        let mut scopes = BTreeSet::new();
        for (name, source) in &self.modules {
            let module = &parses.get(source).module;
            if supplied_files(module).next().is_some() {
                return Err(LoaderError::EmbeddedStdLock(format!(
                    "{name} must use archived provenance pins, since workspace files cannot be fetched"
                )));
            }
            if let Some(import) = source_imports(module).find(|import| !is_std_module(import)) {
                return Err(LoaderError::StdWorkspaceImport {
                    module: name.clone(),
                    import,
                });
            }
            scopes.extend(module.items.iter().filter_map(|item| match &item.kind {
                ItemKind::Scope { name, .. } => Some(name.dotted()),
                _ => None,
            }));
            pinned_source_artifact_refs(root, source, &mut parses, &mut kinds)?;
        }
        let _ = self.artifact_kinds.set(Some(kinds));
        Ok(StdFacts { scopes })
    }

    fn artifact_kinds(&self) -> Option<&BTreeMap<String, ArtifactFormats>> {
        self.artifact_kinds
            .get_or_init(|| {
                let mut kinds = BTreeMap::new();
                let mut parses = ParseCache::default();
                for source in self.modules.values() {
                    pinned_source_artifact_refs(Path::new("std"), source, &mut parses, &mut kinds)
                        .ok()?;
                }
                Some(kinds)
            })
            .as_ref()
    }

    fn digest(&self, path: &str) -> Option<&str> {
        self.store
            .sha256_for_path(&format!("{STD_ARTIFACT_PREFIX}{path}"))
    }

    /// Resolves and validates the std artifacts referenced by `module_names`, populating `store`.
    pub(crate) fn load_artifacts_for_modules(
        &self,
        module_names: &BTreeSet<String>,
        store: &mut MemoryStore,
        config: &DataConfig,
        suggested_fetch: &str,
        keep_fits: bool,
    ) -> Result<(), LoaderError> {
        let mut needed: Vec<LockedArtifact> = Vec::new();
        let mut seen_paths = BTreeSet::new();
        for module in module_names {
            let Some(pin) = self.lock.modules.get(module) else {
                continue;
            };
            for artifact_key in &pin.artifacts {
                if seen_paths.insert(artifact_key.clone())
                    && let Some(artifact_pin) = self.lock.artifacts.get(artifact_key)
                {
                    needed.push(artifact_pin.clone());
                }
            }
        }
        if needed.is_empty() {
            return Ok(());
        }

        let mut to_resolve = Vec::new();
        if config.replay {
            to_resolve = needed;
        } else {
            let guard = self.loaded.read().expect("std data lock poisoned");
            for pin in &needed {
                if guard.validated.contains(&pin.path)
                    && let Some(bytes) = guard.blobs.get(&pin.sha256)
                {
                    store.insert_verified_path(
                        format!("{STD_ARTIFACT_PREFIX}{}", pin.path),
                        pin.sha256.clone(),
                        Arc::clone(bytes),
                    );
                    if keep_fits && let Some(decoded) = guard.fits.get(&pin.sha256) {
                        store.keep_fits(&pin.sha256, decoded.iter().cloned());
                    }
                } else {
                    to_resolve.push(pin.clone());
                }
            }
        }
        if to_resolve.is_empty() {
            return Ok(());
        }

        let resolved = data::resolve_pins(&to_resolve, config, suggested_fetch)?;
        let kinds = self.artifact_kinds();
        let root = Path::new("std");
        let mut newly_validated = Vec::new();
        for pin in &to_resolve {
            let bytes = resolved
                .blobs
                .get(&pin.sha256)
                .expect("resolved batch contains every requested sha256");
            let decoded = validate_artifact(
                &root.join(&pin.path),
                bytes,
                kinds.and_then(|k| k.get(&pin.path)),
                None,
            )?;
            newly_validated.push((
                pin.path.clone(),
                pin.sha256.clone(),
                Arc::clone(bytes),
                decoded,
            ));
        }

        if !config.replay {
            let mut guard = self.loaded.write().expect("std data lock poisoned");
            for (path, sha, bytes, decoded) in &newly_validated {
                guard
                    .blobs
                    .entry(sha.clone())
                    .or_insert_with(|| Arc::clone(bytes));
                guard.validated.insert(path.clone());
                if !decoded.is_empty() {
                    guard
                        .fits
                        .entry(sha.clone())
                        .or_default()
                        .extend(decoded.iter().cloned());
                }
            }
        }

        for (path, sha, bytes, decoded) in newly_validated {
            store.insert_verified_path(format!("{STD_ARTIFACT_PREFIX}{path}"), sha.clone(), bytes);
            if keep_fits && !decoded.is_empty() {
                store.keep_fits(&sha, decoded);
            }
        }
        Ok(())
    }

    /// Bytes identical to an already-loaded std artifact validated under the same declared formats
    /// need no second decode; their digest is the embedded pin's.
    fn validated_artifact(
        &self,
        path: &str,
        formats: Option<&ArtifactFormats>,
        bytes: &[u8],
        with_fits: bool,
    ) -> Option<(String, Arc<[u8]>, Vec<DecodedFits>)> {
        if self.artifact_kinds()?.get(path) != formats {
            return None;
        }
        let sha256 = self.digest(path)?;
        let guard = self.loaded.read().ok()?;
        if !guard.validated.contains(path) {
            return None;
        }
        let blob = guard.blobs.get(sha256)?;
        if **blob != *bytes {
            return None;
        }
        let decoded = if with_fits {
            guard.fits.get(sha256).cloned().unwrap_or_default()
        } else {
            Vec::new()
        };
        Some((sha256.to_owned(), Arc::clone(blob), decoded))
    }
}

/// Parses embedded standard library modules across threads into the process-wide parse slots.
fn parse_in_parallel<'a>(sources: impl Iterator<Item = &'a SourceFile>) {
    let sources: Vec<_> = sources.collect();
    let workers = std::thread::available_parallelism()
        .map_or(1, usize::from)
        .min(4);
    if workers < 2 || sources.len() < 2 {
        return;
    }
    let chunk = sources.len().div_ceil(workers);
    std::thread::scope(|scope| {
        for part in sources.chunks(chunk) {
            scope.spawn(move || {
                let mut parses = ParseCache::default();
                for source in part {
                    parses.get(source);
                }
            });
        }
    });
}

/// Parses the standard library modules of a loaded program across threads ahead of a
/// sequential read that needs all of them.
pub(crate) fn warm_std_parses(modules: &BTreeMap<String, SourceFile>) {
    parse_in_parallel(
        modules
            .iter()
            .filter(|(name, _)| is_std_module(name))
            .map(|(_, source)| source),
    );
}

fn bundle() -> Result<&'static EmbeddedStd, LoaderError> {
    static BUNDLE: OnceLock<Option<EmbeddedStd>> = OnceLock::new();
    match BUNDLE.get_or_init(|| EmbeddedStd::new().ok()) {
        Some(bundle) => Ok(bundle),
        // Construction is deterministic, so repeating it reproduces the exact refusal.
        None => Err(EmbeddedStd::new()
            .err()
            .expect("a refused construction refuses again")),
    }
}

static SEALED: OnceLock<StdFacts> = OnceLock::new();
static VERIFIED: OnceLock<Option<StdFacts>> = OnceLock::new();

/// Whether this process verified the embedded standard library in full.
#[doc(hidden)]
pub fn embedded_std_verified() -> bool {
    VERIFIED.get().is_some_and(Option::is_some)
}

/// Verifies the embedded standard library in full once per process, whatever seal this process
/// accepted, and returns what verification establishes.
pub fn verify_embedded_std_once() -> Result<&'static StdFacts, LoaderError> {
    let verify = || bundle()?.verify();
    match VERIFIED.get_or_init(|| verify().ok()) {
        Some(facts) => Ok(facts),
        None => Err(verify().expect_err("a refused verification refuses again")),
    }
}

/// Accepts an authenticated seal's record that this build's embedded standard library passed
/// full verification, so later uses in this process skip it.
pub fn trust_std_seal(facts: StdFacts) {
    let _ = SEALED.set(facts);
}

/// The facts of the embedded standard library, from a seal this process accepted or else from
/// full verification.
fn std_facts() -> Result<&'static StdFacts, LoaderError> {
    match SEALED.get() {
        Some(facts) => Ok(facts),
        None => verify_embedded_std_once(),
    }
}

#[doc(hidden)]
pub fn embedded_std() -> Result<&'static EmbeddedStd, LoaderError> {
    std_facts()?;
    bundle()
}

pub fn load_and_verify_lockfile(
    root: &Path,
    lock_file_name: &str,
) -> Result<VerifiedLibrary, LoaderError> {
    verify_lockfile(root, lock_file_name, None, ParseCache::default(), true)
}

fn verify_lockfile(
    root: &Path,
    lock_file_name: &str,
    memo: Option<&mut ArtifactMemo>,
    mut parses: ParseCache,
    reuse_embedded: bool,
) -> Result<VerifiedLibrary, LoaderError> {
    let root = canonical_root(root)?;
    let is_std = lock_file_name == STD_LOCK;
    let lock_path = locked_file(&root, lock_file_name).map_err(|error| match error {
        LoaderError::Io { path, source } if is_std && source.kind() == io::ErrorKind::NotFound => {
            LoaderError::MissingStdLock(path)
        }
        error => error,
    })?;
    let lock_bytes = io_at(&lock_path, fs::read(&lock_path))?;
    let lockfile: Lockfile = parse_json_strict(&lock_bytes, &lock_path.to_string_lossy())?;
    if lockfile.schema_version != LOCK_SCHEMA {
        return Err(LoaderError::SchemaVersion(lockfile.schema_version));
    }

    let mut modules = BTreeMap::new();
    let mut pinned_paths = BTreeSet::new();
    let mut artifact_kinds = BTreeMap::new();
    let mut ids = if is_std {
        STD_FILE_ID..=u32::MAX
    } else {
        1..=STD_FILE_ID - 1
    };
    // The embedded bundle only memoizes work on bytes that were already read and pinned here.
    let embedded = (is_std && reuse_embedded)
        .then(|| embedded_std().ok())
        .flatten();
    if let Some(embedded) = embedded {
        parses = embedded.parses.clone();
    }
    for (name, pin) in &lockfile.modules {
        if is_std {
            module_path_to_rel_file(name, None)?;
        } else {
            verify_workspace_module_pin(&root, name, pin)?;
        }
        let id = FileId(ids.next().ok_or(LoaderError::TooManyModules)?);
        let (path, file) = verify_module_pin(&root, pin, id)?;
        if !pinned_paths.insert(path.clone()) {
            return Err(LoaderError::DuplicateModulePath(path));
        }
        modules.insert(name.clone(), file);
    }
    if let Some(path) = plumb_files(&root)?.difference(&pinned_paths).next() {
        return Err(LoaderError::UnpinnedModule(path.clone()));
    }

    if is_std {
        parses.select_core(modules.get("std.core"));
    }
    for (name, file) in &modules {
        verify_module_refs(
            &root,
            name,
            file,
            &lockfile,
            &mut artifact_kinds,
            &mut parses,
        )?;
    }
    let mut store = MemoryStore::default();
    if is_std {
        store.pin_path(STD_ARTIFACT_SEAL, "");
    }
    load_artifact_pins(
        &root,
        lockfile.artifacts.values(),
        &artifact_kinds,
        embedded,
        is_std,
        &mut store,
        memo,
    )?;

    Ok(VerifiedLibrary {
        parses,
        lockfile,
        lock_sha256: sha256_hex(&lock_bytes),
        lock_bytes,
        modules,
        store,
    })
}

fn verify_workspace_module_pin(
    root: &Path,
    name: &str,
    pin: &LockedModule,
) -> Result<(), LoaderError> {
    reject_std_workspace_module(name, Path::new(&pin.path))?;
    if module_path_to_rel_file(name, None)? != Path::new(&pin.path) {
        return Err(LoaderError::InvalidPath(root.join(&pin.path)));
    }
    Ok(())
}

fn reject_std_workspace_module(name: &str, path: &Path) -> Result<(), LoaderError> {
    if is_std_module(name) || is_std_source_path(&path.to_string_lossy()) {
        return Err(LoaderError::ReservedStdModule(name.to_string()));
    }
    Ok(())
}

fn verify_module_pin(
    root: &Path,
    pin: &LockedModule,
    id: FileId,
) -> Result<(PathBuf, SourceFile), LoaderError> {
    let path = locked_file(root, &pin.path)?;
    if !is_plumb_file(&path) {
        return Err(LoaderError::InvalidPath(path));
    }
    let bytes = io_at(&path, fs::read(&path))?;
    if let Some(actual) = pin_mismatch(&bytes, &pin.sha256, pin.byte_length) {
        return Err(LoaderError::ModuleHashMismatch {
            path,
            expected: pin_label(&pin.sha256, pin.byte_length),
            actual,
        });
    }
    let mut file = source_file(&path, bytes)?;
    file.id = id;
    Ok((path, file))
}

fn verify_module_refs(
    root: &Path,
    name: &str,
    file: &SourceFile,
    lockfile: &Lockfile,
    artifact_kinds: &mut BTreeMap<String, ArtifactFormats>,
    parses: &mut ParseCache,
) -> Result<BTreeSet<String>, LoaderError> {
    let pin = &lockfile.modules[name];
    library::check_pins(name, file, pin, lockfile, parses)?;
    let mut refs = pinned_source_artifact_refs(root, file, parses, artifact_kinds)?;
    library::check_artifacts(name, &refs)?;
    if library::is_vendor(name) && !refs.iter().eq(&pin.artifacts) {
        return Err(LoaderError::Library(format!(
            "data pins for `{name}` differ from its source"
        )));
    }
    for artifact in &refs {
        if !lockfile.artifacts.values().any(|pin| &pin.path == artifact) {
            return Err(LoaderError::UnpinnedArtifact {
                module: name.to_string(),
                artifact: artifact.clone(),
            });
        }
    }
    if !refs.is_empty() {
        for declared in supplied_files(&parses.get(file).module) {
            check_provenance_pin(root, &lockfile.artifacts, declared)?;
        }
    }
    for artifact in &pin.artifacts {
        let pin =
            lockfile
                .artifacts
                .get(artifact)
                .ok_or_else(|| LoaderError::UnpinnedArtifact {
                    module: name.to_string(),
                    artifact: artifact.clone(),
                })?;
        refs.insert(pin.path.clone());
    }
    Ok(refs)
}

fn load_artifact_pins<'a>(
    root: &Path,
    pins: impl Iterator<Item = &'a LockedArtifact>,
    artifact_kinds: &BTreeMap<String, ArtifactFormats>,
    embedded: Option<&EmbeddedStd>,
    is_std: bool,
    store: &mut MemoryStore,
    mut memo: Option<&mut ArtifactMemo>,
) -> Result<(), LoaderError> {
    for pin in pins {
        let path = locked_file(root, &pin.path)?;
        let (bytes, read_digest) = read_artifact(&path, memo.as_deref_mut())?;
        let kind = artifact_kinds.get(&pin.path);
        let key = if is_std {
            format!("{STD_ARTIFACT_PREFIX}{}", pin.path)
        } else {
            pin.path.clone()
        };
        let shared =
            embedded.and_then(|e| e.validated_artifact(&pin.path, kind, &bytes, memo.is_some()));
        let decoded = match &shared {
            Some((.., decoded)) => decoded.clone(),
            None if lake_metadata(&path) => Vec::new(),
            None => validate_artifact(
                &path,
                &bytes,
                kind,
                memo.as_deref_mut().zip(read_digest.as_deref()),
            )?,
        };
        let length = bytes.len() as u64;
        let validate_lake = shared.is_none() && lake_metadata(&path);
        let digest = match (shared, read_digest) {
            (Some((digest, blob, _)), _) => {
                store.insert_verified_path(key, digest.clone(), blob);
                digest
            }
            (None, Some(digest)) => {
                store.insert_verified_path(key, digest.clone(), bytes);
                digest
            }
            (None, None) => store.insert_hashed(key, bytes),
        };
        if digest != pin.sha256 || length != pin.byte_length {
            return Err(LoaderError::ArtifactHashMismatch {
                path,
                expected: pin_label(&pin.sha256, pin.byte_length),
                actual: pin_label(&digest, length),
            });
        }
        store.keep_fits(&digest, decoded);
        if validate_lake {
            validate_artifact(
                &path,
                store.bytes(&digest).expect("inserted above"),
                kind,
                None,
            )?;
        }
    }
    Ok(())
}

/// The bytes of an artifact file, with their digest when a worker's memo read them.
fn read_artifact(
    path: &Path,
    memo: Option<&mut ArtifactMemo>,
) -> Result<(Arc<[u8]>, Option<String>), LoaderError> {
    match memo {
        Some(memo) => memo.read(path).map(|(bytes, digest)| (bytes, Some(digest))),
        None => Ok((io_at(path, fs::read(path))?.into(), None)),
    }
}

pub(crate) fn pin_embedded_std_artifacts(store: &mut MemoryStore) -> Result<(), LoaderError> {
    let embedded = embedded_std()?;
    store.extend_from(&embedded.store);
    Ok(())
}

pub(crate) fn load_embedded_std_artifacts_for(
    store: &mut MemoryStore,
    module_names: &BTreeSet<String>,
) -> Result<(), LoaderError> {
    let embedded = embedded_std()?;
    let mut config = DataConfig::from_env(false)?;
    config.emit_notice = false;
    embedded.load_artifacts_for_modules(
        module_names,
        store,
        &config,
        "plumb data fetch --all",
        true,
    )
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct ArtifactFormats {
    kind: ArtifactKind,
    options: BTreeSet<ArtifactOptions>,
}

type DecodedFits = (fits::Config, (fits::Data, usize));

/// Checks that the bytes decode in every declared format, and returns the FITS decodings so the
/// store can keep them.
fn validate_artifact(
    path: &Path,
    bytes: &[u8],
    format: Option<&ArtifactFormats>,
    mut memo: Option<(&mut ArtifactMemo, &str)>,
) -> Result<Vec<DecodedFits>, LoaderError> {
    // Declared formats decode the same bytes alike wherever they live.
    if let (Some((memo, digest)), Some(formats)) = (&memo, format)
        && memo.validated(digest, formats)
    {
        return Ok(formats
            .options
            .iter()
            .filter_map(|option| match option {
                ArtifactOptions::Fits(cfg) => Some((cfg.clone(), memo.fits(digest, cfg)?)),
                _ => None,
            })
            .collect());
    }
    plumb_domain::data::reject_lfs_pointer(bytes).map_err(|e| {
        LoaderError::InvalidDataArtifact {
            path: path.into(),
            detail: e.to_string(),
        }
    })?;
    let label = path.to_string_lossy();
    let kind = format.map(|f| f.kind);
    let mut decoded = Vec::new();
    let result = match kind {
        Some(ArtifactKind::Csv | ArtifactKind::Fits) => {
            format.unwrap().options.iter().try_for_each(|option| {
                match option {
                    ArtifactOptions::Csv(cfg) => {
                        plumb_domain::data::csv::decode(bytes, cfg).map(|_| ())
                    }
                    ArtifactOptions::Fits(cfg) => match memo
                        .as_mut()
                        .and_then(|(memo, digest)| memo.fits(digest, cfg))
                    {
                        Some(data) => Ok(data),
                        None => {
                            if let Some((memo, _)) = &mut memo {
                                memo.stats.decoded += 1;
                            }
                            fits::decode_with(bytes, cfg)
                        }
                    }
                    .map(|data| decoded.push((cfg.clone(), data))),
                    ArtifactOptions::Json => {
                        unreachable!("binary and text formats have decoding options")
                    }
                }
                .map_err(|e| e.to_string())
            })
        }
        Some(ArtifactKind::Axes) => {
            check_artifact_schema::<AxesArtifact>(bytes, &label, "plumb.axis_manifest/v1", |a| {
                &a.schema_version
            })
        }
        Some(ArtifactKind::Table) => {
            check_artifact_schema::<TableArtifact>(bytes, &label, "plumb.table/v1", |a| {
                &a.schema_version
            })
        }
        Some(ArtifactKind::Matrix) => {
            check_artifact_schema::<MatrixArtifact>(bytes, &label, "plumb.matrix/v1", |a| {
                &a.schema_version
            })
        }
        None if path.ends_with("lake-manifest.json") => lake_manifest(bytes, &label)
            .and_then(|manifest| validate_lake_paths(path.parent().unwrap(), &manifest)),
        None if path.ends_with("lean-toolchain") => validate_lean_toolchain(bytes),
        None if path.extension().is_some_and(|ext| ext == "json") => {
            parse_json_strict::<serde::de::IgnoredAny>(bytes, &label)
                .map(|_| ())
                .map_err(|error| error.to_string())
        }
        None => Ok(()),
    };
    if result.is_ok()
        && let (Some((memo, digest)), Some(formats)) = (memo, format)
    {
        memo.keep(digest, formats, &decoded);
    }
    result
        .map(|()| decoded)
        .map_err(|detail| LoaderError::InvalidDataArtifact {
            path: path.to_path_buf(),
            detail: match kind {
                Some(kind) => format!("expected {kind:?}: {detail}"),
                None => detail,
            },
        })
}

pub(crate) fn lake_manifest(bytes: &[u8], label: &str) -> Result<serde_json::Value, String> {
    use serde_json::Value;

    let paths = |value: &Value, fields: &[&str]| -> Result<(), String> {
        for &field in fields {
            if let Some(path) = value.get(field).filter(|path| !path.is_null()) {
                let path = path
                    .as_str()
                    .ok_or_else(|| format!("expected a path in `{field}`"))?;
                validate_relative(path).map_err(|e| e.to_string())?;
            }
        }
        Ok(())
    };
    let manifest = parse_json_strict::<Value>(bytes, label).map_err(|e| e.to_string())?;
    if manifest["version"].as_str().is_none_or(str::is_empty) {
        return Err("Lake manifest requires a string version".into());
    }
    paths(&manifest, &["packagesDir", "lakeDir"])?;
    let packages = match manifest.get("packages") {
        Some(value) => value
            .as_array()
            .ok_or("expected a Lake manifest packages array")?
            .as_slice(),
        None => &[],
    };
    let mut names = BTreeSet::new();
    for package in packages {
        let name = package["name"]
            .as_str()
            .ok_or("Lake package requires a name")?;
        validate_relative(name).map_err(|e| e.to_string())?;
        if name.contains('/') || matches!(name, ".git" | ".lake") {
            return Err("Lake package name must be a single path component".into());
        }
        if !names.insert(name) {
            return Err(format!("duplicate Lake package name `{name}`"));
        }
        paths(
            package,
            &["dir", "packagesDir", "subDir", "configFile", "manifestFile"],
        )?;
    }
    Ok(manifest)
}

fn validate_lake_paths(root: &Path, manifest: &serde_json::Value) -> Result<(), String> {
    let check = |relative: &str| -> Result<(), String> {
        let mut path = root.to_path_buf();
        for part in Path::new(relative).components() {
            path.push(part);
            match path.symlink_metadata() {
                Ok(meta) if meta.is_symlink() => {
                    return Err(format!("symlink in Lake path `{relative}`"));
                }
                Ok(_) => (),
                Err(e) if e.kind() == io::ErrorKind::NotFound => break,
                Err(e) => return Err(e.to_string()),
            }
        }
        Ok(())
    };
    for field in ["packagesDir", "lakeDir"] {
        if let Some(path) = manifest[field].as_str() {
            check(path)?;
        }
    }
    if let Some(packages) = manifest["packages"].as_array() {
        let packages_dir = manifest["packagesDir"].as_str().unwrap_or(".lake/packages");
        for package in packages {
            let base = if let Some(dir) = package["dir"].as_str() {
                if Path::new(dir)
                    .components()
                    .any(|part| part.as_os_str() == ".git")
                {
                    return Err(format!("Lake package path `{dir}` refers to Git metadata"));
                }
                dir.to_owned()
            } else {
                format!("{packages_dir}/{}", package["name"].as_str().unwrap())
            };
            check(&base)?;
            let base = match package["subDir"].as_str() {
                Some(subdir) => {
                    let base = format!("{base}/{subdir}");
                    check(&base)?;
                    base
                }
                None => base,
            };
            for field in ["packagesDir", "configFile", "manifestFile"] {
                if let Some(path) = package[field].as_str() {
                    check(&format!("{base}/{path}"))?;
                }
            }
        }
    }
    Ok(())
}

fn validate_lean_toolchain(bytes: &[u8]) -> Result<(), String> {
    let text = std::str::from_utf8(bytes).map_err(|_| "lean-toolchain must be UTF-8")?;
    let valid_part = |part: &str| {
        !part.is_empty()
            && !matches!(part, "." | "..")
            && part
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b"._-".contains(&b))
    };
    let valid_spec = |spec: &str| match spec.split_once(':') {
        Some((origin, tag)) => {
            origin
                .split_once('/')
                .is_some_and(|(owner, repo)| valid_part(owner) && valid_part(repo))
                && valid_part(tag)
        }
        None => valid_part(spec),
    };
    if text.lines().count() != 1 || !valid_spec(text.trim()) {
        return Err("lean-toolchain requires one non-empty toolchain identifier".into());
    }
    Ok(())
}

fn check_artifact_schema<T: for<'de> Deserialize<'de>>(
    bytes: &[u8],
    label: &str,
    expected: &str,
    version: impl Fn(&T) -> &str,
) -> Result<(), String> {
    let artifact = parse_json_strict(bytes, label).map_err(|error| error.to_string())?;
    let actual = version(&artifact);
    if actual != expected {
        return Err(format!("schema_version `{actual}` is not `{expected}`"));
    }
    Ok(())
}

/// Generates revision 1 module and `from "..."` artifact pins under the `std` prefix.
pub fn generate_lockfile(root: &Path) -> Result<Lockfile, LoaderError> {
    generate_lockfile_with_prefix(root, Some("std"))
}

pub fn generate_lockfile_with_prefix(
    root: &Path,
    module_prefix: Option<&str>,
) -> Result<Lockfile, LoaderError> {
    generate_lockfile_with_existing(root, module_prefix, None)
}

pub fn generate_lockfile_with_existing(
    root: &Path,
    module_prefix: Option<&str>,
    existing: Option<&Lockfile>,
) -> Result<Lockfile, LoaderError> {
    build_lockfile(root, module_prefix, existing, UnitSymbols::default()).map(|(lock, _)| lock)
}

fn build_lockfile(
    root: &Path,
    module_prefix: Option<&str>,
    existing: Option<&Lockfile>,
    mut symbols: UnitSymbols,
) -> Result<(Lockfile, BTreeSet<String>), LoaderError> {
    let root = canonical_root(root)?;
    let mut modules = BTreeMap::new();
    let mut referees = BTreeSet::new();
    let mut artifact_kinds = BTreeMap::new();
    let mut provenance = Vec::new();
    let mut files = plumb_files(&root)?;
    let core = if module_prefix == Some("std") {
        files.take(&root.join("core.plumb"))
    } else {
        None
    };
    for path in core.into_iter().chain(files) {
        let relative = path.strip_prefix(&root).expect("walked from root");
        let relative_text = relative
            .to_str()
            .ok_or_else(|| LoaderError::InvalidPath(path.clone()))?
            .replace(MAIN_SEPARATOR, "/");
        let stem = relative_text
            .strip_suffix(".plumb")
            .expect("walked .plumb files");
        let dotted_stem = stem.replace('/', ".");
        let name = match module_prefix {
            Some(prefix) => format!("{prefix}.{dotted_stem}"),
            None => dotted_stem,
        };
        if module_prefix.is_none() {
            reject_std_workspace_module(&name, relative)?;
        }
        if module_path_to_rel_file(&name, module_prefix)? != relative {
            return Err(LoaderError::InvalidPath(path));
        }
        let path = rooted_file(&root, relative)?;
        let bytes = io_at(&path, fs::read(&path))?;
        let sha256 = sha256_hex(&bytes);
        let byte_length = bytes.len() as u64;
        let source = source_file(&path, bytes)?;
        if name == "std.core" && module_prefix == Some("std") {
            symbols = UnitSymbols::for_core(Some(&source));
        }
        let parsed = symbols.parse(&source);
        let module = locked_declarations(&source, &parsed)?;
        provenance.extend(supplied_files(module).cloned());
        if module_prefix.is_none() && library::is_vendor(&name) {
            library::check_source(&name, &parsed)?;
        }
        if module
            .items
            .iter()
            .any(|i| matches!(i.kind, ItemKind::Scope { .. }))
        {
            referees.insert(name.clone());
        }
        let mod_artifacts: Vec<_> = record_artifact_refs(&root, module, &mut artifact_kinds, true)?
            .into_iter()
            .collect();
        let (revision, supersedes) = match existing.and_then(|prev| prev.modules.get(&name)) {
            Some(old) if old.sha256 == sha256 && old.byte_length == byte_length => {
                (old.revision, old.supersedes)
            }
            Some(old) => (old.revision.saturating_add(1), Some(old.revision)),
            None => (1, None),
        };
        modules.insert(
            name,
            LockedModule {
                path: relative_text,
                sha256,
                byte_length,
                revision,
                supersedes,
                imports: source_imports(module).collect(),
                artifacts: mod_artifacts,
            },
        );
    }
    let mut artifacts = BTreeMap::new();
    for relative in modules
        .values()
        .flat_map(|module| module.artifacts.iter())
        .cloned()
        .collect::<BTreeSet<_>>()
    {
        let kind = artifact_kinds.get(&relative);
        let path = locked_file(&root, &relative)?;
        let bytes = io_at(&path, fs::read(&path))?;
        validate_artifact(&path, &bytes, kind, None)?;
        let axis_roles =
            if module_prefix == Some("std") && kind.is_some_and(|k| k.kind == ArtifactKind::Axes) {
                Some(discovery::axis_roles(&path, &bytes)?.into_iter().collect())
            } else {
                None
            };
        artifacts.insert(
            relative.clone(),
            LockedArtifact {
                axis_roles,
                path: relative,
                sha256: sha256_hex(&bytes),
                byte_length: bytes.len() as u64,
            },
        );
    }
    for file in &provenance {
        check_provenance_pin(&root, &artifacts, file)?;
    }
    let lock = Lockfile {
        schema_version: LOCK_SCHEMA.into(),
        modules,
        artifacts,
    };
    if module_prefix.is_none() {
        library::check_dependencies(&lock)?;
    }
    Ok((lock, referees))
}

pub fn check_lockfile_up_to_date(
    root: &Path,
    lock_file_name: &str,
    module_prefix: Option<&str>,
) -> Result<Lockfile, LoaderError> {
    lockfile_for(
        root,
        lock_file_name,
        module_prefix,
        true,
        ParseCache::default(),
    )
}

pub fn write_lockfile_atomic(
    root: &Path,
    lock_file_name: &str,
    module_prefix: Option<&str>,
) -> Result<Lockfile, LoaderError> {
    lockfile_for(
        root,
        lock_file_name,
        module_prefix,
        false,
        ParseCache::default(),
    )
}

pub(crate) fn lockfile_for(
    root: &Path,
    lock_file_name: &str,
    module_prefix: Option<&str>,
    check: bool,
    parses: ParseCache,
) -> Result<Lockfile, LoaderError> {
    prepare_lock(
        root,
        lock_file_name,
        module_prefix,
        if check {
            LockAction::Check
        } else {
            LockAction::Update
        },
        parses,
    )
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum LockAction {
    Check,
    Update,
    Review,
}

#[cfg(unix)]
fn workspace_guard(root: &Path) -> Result<fs::File, LoaderError> {
    let dir = io_at(root, fs::File::open(root))?;
    io_at(root, dir.lock())?;
    Ok(dir)
}

fn prepare_lock(
    root: &Path,
    lock_file_name: &str,
    module_prefix: Option<&str>,
    action: LockAction,
    parses: ParseCache,
) -> Result<Lockfile, LoaderError> {
    let root_canon = canonical_root(root)?;
    let check = action == LockAction::Check;
    #[cfg(unix)]
    let _guard = (!check).then(|| workspace_guard(&root_canon)).transpose()?;
    let symbols = parses.symbols().clone();
    let existing = if check {
        Some(verify_lockfile(&root_canon, lock_file_name, None, parses, true)?.lockfile)
    } else {
        load_existing_lockfile(&root_canon, lock_file_name)?.map(|(lock, _)| lock)
    };
    let (lock, referees) = build_lockfile(&root_canon, module_prefix, existing.as_ref(), symbols)?;
    if check {
        if existing.as_ref() != Some(&lock) {
            return Err(LoaderError::LockfileOutOfDate(
                root_canon.join(lock_file_name),
            ));
        }
        return Ok(lock);
    }
    if module_prefix.is_none() && action != LockAction::Review {
        library::require_review(existing.as_ref(), &lock, referees)?;
    }
    persist_lock(&root_canon, lock_file_name, &lock)?;
    Ok(lock)
}

fn lock_bytes(lock: &Lockfile) -> Vec<u8> {
    let mut bytes = serde_json::to_vec_pretty(lock).expect("lockfile serializes");
    bytes.push(b'\n');
    bytes
}

fn temporary_output(parent: &Path) -> io::Result<tempfile::NamedTempFile> {
    let mut builder = tempfile::Builder::new();
    builder.prefix(".plumb-");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        builder.permissions(fs::Permissions::from_mode(0o666));
    }
    builder.tempfile_in(parent)
}

fn persist_lock(root: &Path, name: &str, lock: &Lockfile) -> Result<(), LoaderError> {
    let path = root.join(name);
    let mut tmp = io_at(&path, temporary_output(root))?;
    io_at(&path, tmp.write_all(&lock_bytes(lock)))?;
    io_at(&path, tmp.as_file().sync_all())?;
    io_at(&path, tmp.persist(&path).map_err(|e| e.error))?;
    Ok(())
}

pub(crate) fn load_existing_lockfile(
    root_canon: &Path,
    lock_file_name: &str,
) -> Result<Option<(Lockfile, String)>, LoaderError> {
    let candidate = root_canon.join(lock_file_name);
    match candidate.symlink_metadata() {
        Ok(_) => {
            let lock_path = locked_file(root_canon, lock_file_name)?;
            let bytes = io_at(&lock_path, fs::read(&lock_path))?;
            let lock: Lockfile = parse_json_strict(&bytes, &lock_path.to_string_lossy())?;
            if lock.schema_version != LOCK_SCHEMA {
                return Err(LoaderError::SchemaVersion(lock.schema_version));
            }
            Ok(Some((lock, sha256_hex(&bytes))))
        }
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(error) => Err(LoaderError::Io {
            path: candidate,
            source: error,
        }),
    }
}

pub fn module_path_to_rel_file(
    dotted: &str,
    strip_prefix: Option<&str>,
) -> Result<PathBuf, LoaderError> {
    let invalid = || LoaderError::InvalidPath(PathBuf::from(dotted));
    if !dotted.split('.').all(valid_identifier)
        || Kw::from_word(dotted.split('.').next().unwrap_or_default()).is_some()
    {
        return Err(invalid());
    }
    let relative = match strip_prefix {
        Some(prefix) => dotted
            .strip_prefix(prefix)
            .and_then(|rest| rest.strip_prefix('.'))
            .ok_or_else(invalid)?,
        None => dotted,
    };
    let mut path: PathBuf = relative.split('.').collect();
    path.set_extension("plumb");
    Ok(path)
}

pub fn load_program(
    entry_path: &Path,
    workspace_root: Option<&Path>,
    std_root: Option<&Path>,
) -> Result<LoadedProgram, LoaderError> {
    load_program_with_lock_mode(entry_path, workspace_root, std_root, false)
}

pub fn load_program_with_lock_mode(
    entry_path: &Path,
    workspace_root: Option<&Path>,
    std_root: Option<&Path>,
    locked: bool,
) -> Result<LoadedProgram, LoaderError> {
    load_library(
        Some(entry_path),
        workspace_root,
        std_root,
        false,
        None,
        None,
        LoadMode::Run {
            locked,
            offline: false,
        },
        None,
    )
}

/// Loads a program for a check, reading artifacts through a worker's memo.
pub(crate) fn load_program_in(
    entry_path: &Path,
    std_root: Option<&Path>,
    locked: bool,
    offline: bool,
    memo: Option<&mut ArtifactMemo>,
) -> Result<LoadedProgram, LoaderError> {
    load_library(
        Some(entry_path),
        None,
        std_root,
        false,
        None,
        None,
        LoadMode::Run { locked, offline },
        memo,
    )
}

pub fn load_audit_program(
    entry_path: &Path,
    std_root: Option<&Path>,
    scope: Option<&str>,
    locked: bool,
) -> Result<LoadedProgram, LoaderError> {
    load_audit_program_in(entry_path, std_root, scope, None, locked, false, None)
}

/// Loads a program for an audit, reading artifacts through a worker's memo when one is given.
pub(crate) fn load_audit_program_in(
    entry_path: &Path,
    std_root: Option<&Path>,
    scope: Option<&str>,
    case: Option<&str>,
    locked: bool,
    offline: bool,
    memo: Option<&mut ArtifactMemo>,
) -> Result<LoadedProgram, LoaderError> {
    load_library(
        Some(entry_path),
        None,
        std_root,
        true,
        scope,
        case,
        LoadMode::Run { locked, offline },
        memo,
    )
}

/// Load the referee without picking a candidate, using the same pins and data as an audit.
pub(crate) fn load_scope_in(
    scope: &str,
    std_root: Option<&Path>,
    locked: bool,
    offline: bool,
    read_only: bool,
    memo: Option<&mut ArtifactMemo>,
) -> Result<LoadedProgram, LoaderError> {
    load_library(
        None,
        None,
        std_root,
        true,
        Some(scope),
        None,
        if read_only {
            LoadMode::ReadOnly { locked }
        } else {
            LoadMode::Run { locked, offline }
        },
        memo,
    )
}

pub(crate) fn load_replay_program(
    entry_path: &Path,
    std_root: Option<&Path>,
    scope: Option<&str>,
    case: Option<&str>,
) -> Result<LoadedProgram, LoaderError> {
    load_library(
        Some(entry_path),
        None,
        std_root,
        scope.is_some(),
        scope,
        case,
        LoadMode::Replay,
        None,
    )
}

enum LoadMode {
    Run {
        locked: bool,
        offline: bool,
    },
    /// Scope inspection may coexist with an unpinned candidate but must not cache data.
    ReadOnly {
        locked: bool,
    },
    Replay,
}

#[allow(clippy::too_many_arguments)]
fn load_library(
    entry: Option<&Path>,
    workspace_root: Option<&Path>,
    std_root: Option<&Path>,
    external_audit: bool,
    requested_scope: Option<&str>,
    requested_case: Option<&str>,
    mode: LoadMode,
    mut memo: Option<&mut ArtifactMemo>,
) -> Result<LoadedProgram, LoaderError> {
    let (locked, offline) = match mode {
        LoadMode::Run { locked, offline } => (locked, offline),
        LoadMode::ReadOnly { locked } => (locked, true),
        LoadMode::Replay => (true, true),
    };
    let discovery = entry.is_none();
    let entry_path = entry.unwrap_or(Path::new("."));
    let entry_absolute = io_at(entry_path, entry_path.canonicalize())?;
    if locked && !discovery {
        reject_redirected_locked_entry(entry_path, &entry_absolute)?;
    }
    let explicit_workspace = workspace_root.map(canonical_root).transpose()?;
    let directory = discovery.then_some(entry_absolute.as_path());
    let lock_root =
        find_workspace_lock_root(explicit_workspace.as_deref().or(directory), &entry_absolute)?;
    let workspace_root = explicit_workspace
        .or_else(|| lock_root.clone())
        .or_else(|| {
            directory
                .or_else(|| entry_absolute.parent())
                .map(Path::to_path_buf)
        })
        .ok_or_else(|| LoaderError::InvalidPath(entry_absolute.clone()))?;
    let std_root = std_root.map(canonical_root).transpose()?;
    let mut workspace_lock_sha256 = None;
    let workspace_lock = if locked
        && !std_root
            .as_ref()
            .is_some_and(|r| entry_absolute.starts_with(r))
    {
        let root = lock_root.unwrap_or_else(|| workspace_root.clone());
        let (lock, digest) = load_existing_lockfile(&root, WORKSPACE_LOCK)?
            .ok_or_else(|| LoaderError::MissingWorkspaceLock(root.join(WORKSPACE_LOCK)))?;
        workspace_lock_sha256 = Some(digest);
        Some((root, lock))
    } else {
        None
    };
    let std_facts = if std_root.is_some() {
        &StdFacts::default()
    } else if matches!(mode, LoadMode::Replay) {
        verify_embedded_std_once()?
    } else {
        std_facts()?
    };
    let (mut std_sources, std_entry, mut store, std_lock_sha256, mut parses, std_digests) =
        match std_root.as_deref() {
            Some(root) => {
                let mut library = verify_lockfile(
                    root,
                    STD_LOCK,
                    memo.as_deref_mut(),
                    ParseCache::default(),
                    !matches!(mode, LoadMode::Replay),
                )?;
                let entry = if !discovery && let Ok(relative) = entry_absolute.strip_prefix(root) {
                    let (name, pin) = library
                        .lockfile
                        .modules
                        .iter()
                        .find(|(_, pin)| Path::new(&pin.path) == relative)
                        .ok_or_else(|| LoaderError::UnpinnedModule(entry_absolute.clone()))?;
                    let source = library.modules.get_mut(name).expect("verified module pin");
                    source.id = FileId(0);
                    source.name = format!("std/{}", pin.path);
                    *source = source.clone().verified_as(name.clone());
                    Some(source.clone())
                } else {
                    None
                };
                (
                    library.modules,
                    entry,
                    library.store,
                    library.lock_sha256,
                    library.parses,
                    module_digests(&library.lockfile),
                )
            }
            None => {
                let embedded = embedded_std()?;
                (
                    embedded.modules.clone(),
                    None,
                    embedded.store.clone(),
                    embedded.lock_sha256.clone(),
                    embedded.parses.clone(),
                    embedded.module_sha256.clone(),
                )
            }
        };

    // A locked workspace is checked as locked: every pin must hold, imported or not.
    let mut workspace_artifact_kinds = BTreeMap::new();
    let mut pinned_sources = BTreeMap::new();
    let mut workspace_ids = 1..STD_FILE_ID;
    if let Some((root, lock)) = &workspace_lock {
        let mut pinned_paths = BTreeSet::new();
        for (name, pin) in &lock.modules {
            verify_workspace_module_pin(root, name, pin)?;
            let id = if root.join(&pin.path) == entry_absolute {
                FileId(0)
            } else {
                FileId(workspace_ids.next().ok_or(LoaderError::TooManyModules)?)
            };
            let (path, file) = verify_module_pin(root, pin, id)?;
            verify_module_refs(
                root,
                name,
                &file,
                lock,
                &mut workspace_artifact_kinds,
                &mut parses,
            )?;
            if !pinned_paths.insert(path.clone()) {
                return Err(LoaderError::DuplicateModulePath(path));
            }
            pinned_sources.insert(name.clone(), (path, file));
        }
        if let Some(path) = plumb_files(root)?.difference(&pinned_paths).next() {
            return Err(LoaderError::UnpinnedModule(path.clone()));
        }
    }
    let mut libraries = library::Live::default();
    let entry_file = if discovery {
        SourceFile::new("scope discovery", "")
    } else if let Some(entry) = std_entry {
        entry
    } else {
        let relative = entry_absolute
            .strip_prefix(&workspace_root)
            .unwrap_or_else(|_| {
                entry_absolute
                    .file_name()
                    .map(Path::new)
                    .unwrap_or(&entry_absolute)
            });
        let relative = relative.to_string_lossy();
        let entry_name = relative.strip_suffix(".plumb").unwrap_or(&relative);
        if workspace_root.ends_with("std") {
            return Err(LoaderError::ReservedStdModule(entry_name.into()));
        }
        reject_std_workspace_module(entry_name, Path::new(relative.as_ref()))?;

        let module = entry_name.replace(MAIN_SEPARATOR, ".");
        let mut file = if workspace_lock.is_some() {
            pinned_sources
                .values()
                .find(|(path, _)| *path == entry_absolute)
                .map(|(_, file)| file.clone())
                .ok_or_else(|| LoaderError::UnpinnedModule(entry_absolute.clone()))?
        } else if library::is_vendor(&module) {
            if module_path_to_rel_file(&module, None)? != Path::new(relative.as_ref()) {
                return Err(LoaderError::InvalidPath(entry_absolute.clone()));
            }
            libraries.source(
                &workspace_root,
                &module,
                &mut workspace_artifact_kinds,
                &mut parses,
            )?
        } else {
            require_regular_file(&entry_absolute)?;
            let bytes = io_at(&entry_absolute, fs::read(&entry_absolute))?;
            source_file(entry_path, bytes)?
        };
        if module_path_to_rel_file(&module, None)
            .is_ok_and(|path| path == Path::new(relative.as_ref()))
        {
            file = file.verified_as(module);
        }
        file.name = relative.into_owned();
        file
    };

    let entry_parse = parses.get(&entry_file);
    let entry = &entry_parse.module;
    let inline_scope = entry.items.iter().find_map(|item| match &item.kind {
        ItemKind::Audit {
            scope, experiment, ..
        } if requested_case
            .is_none_or(|name| experiment.as_ref().is_some_and(|e| e.name.text == name)) =>
        {
            Some(scope.dotted())
        }
        _ => None,
    });
    let audit = external_audit || inline_scope.is_some();
    let scope = requested_scope.or(inline_scope.as_deref());
    let mut pending: BTreeSet<_> = entry.imports.iter().map(|i| i.path.dotted()).collect();
    if std_sources.contains_key("std.core") {
        pending.insert("std.core".to_string());
    }
    let mut std_has_scope = false;
    if audit && std_root.is_none() {
        // Verification or the seal established both properties for the embedded bundle.
        std_has_scope = scope.is_some_and(|scope| std_facts.scopes.contains(scope));
    } else if audit {
        parse_in_parallel(std_sources.values());
        for (name, file) in &std_sources {
            let parsed = parses.get(file);
            std_has_scope |= scope.is_some_and(|scope| declares_scope(&parsed.module, scope));
            if let Some(import) =
                source_imports(&parsed.module).find(|import| !is_std_module(import))
            {
                return Err(LoaderError::StdWorkspaceImport {
                    module: name.clone(),
                    import,
                });
            }
        }
    }
    let mut modules = BTreeMap::new();
    if audit
        && workspace_lock.is_none()
        && let Some(scope) = scope
        && !std_has_scope
    {
        let root = &workspace_root;
        // Never walk an arbitrary working directory looking for an unpinned referee.
        if discovery && !root.join(WORKSPACE_LOCK).exists() {
            return Err(if is_std_module(scope) {
                LoaderError::UnknownStdScope(scope.to_owned())
            } else {
                LoaderError::MissingWorkspaceLock(root.join(WORKSPACE_LOCK))
            });
        }
        let mut load = || -> Result<(), LoaderError> {
            let roots = find_local_referees(root, &entry_absolute, scope, parses.symbols())?;
            if roots.is_empty() {
                if !is_std_module(scope) && root.join(WORKSPACE_LOCK).exists() {
                    return Err(LoaderError::MissingLocalScope(scope.to_owned()));
                }
                return Ok(());
            }
            let (lock, _) = load_existing_lockfile(root, WORKSPACE_LOCK)?
                .ok_or_else(|| LoaderError::MissingWorkspaceLock(root.join(WORKSPACE_LOCK)))?;
            let (sources, artifacts) = verify_locked_closure(
                root,
                Some(&entry_absolute),
                roots,
                &lock,
                &mut parses,
                &mut workspace_ids,
                memo.as_deref_mut(),
            )?;
            // Scope discovery uses live files. Only the verified snapshot can supply it.
            if !sources
                .values()
                .any(|file| declares_scope(&parses.get(file).module, scope))
            {
                return Err(LoaderError::MissingLocalScope(scope.to_owned()));
            }
            store.extend_from(&artifacts);
            modules.extend(sources);
            Ok(())
        };
        load().map_err(|source| LoaderError::LocalReferee {
            scope: scope.to_owned(),
            root: root.clone(),
            source: Box::new(source),
        })?;
    }
    let std_names: Vec<_> = std_sources.keys().cloned().collect();
    while let Some(name) = pending.pop_first() {
        if modules.contains_key(&name) {
            continue;
        }
        let source = if is_std_module(&name) {
            std_sources
                .remove(&name)
                .ok_or_else(|| LoaderError::UnknownStdImport {
                    help: format!(
                        "{}\nhelp: run `plumb list modules` to see available modules.",
                        suggestion(&name, std_names.iter().map(String::as_str))
                    ),
                    name: name.clone(),
                })?
        } else {
            let relative = module_path_to_rel_file(&name, None)?;
            let path = workspace_root.join(&relative);
            reject_std_workspace_module(&name, &relative)?;
            if workspace_lock.is_some() {
                let (_, file) = pinned_sources
                    .get(&name)
                    .filter(|(pinned, _)| *pinned == path)
                    .ok_or_else(|| LoaderError::UnpinnedModule(path.clone()))?;
                if path == entry_absolute {
                    entry_file.clone()
                } else {
                    file.clone()
                }
            } else {
                let source = if library::is_vendor(&name) && path != entry_absolute {
                    libraries.source(
                        &workspace_root,
                        &name,
                        &mut workspace_artifact_kinds,
                        &mut parses,
                    )?
                } else {
                    read_import(&workspace_root, &relative, &entry_absolute, &entry_file)?
                };
                if audit
                    && !std_has_scope
                    && path != entry_absolute
                    && let Some(scope) = scope
                    && declares_scope(&parses.get(&source).module, scope)
                {
                    // A live import may have been edited since scope discovery.
                    return Err(LoaderError::LocalReferee {
                        scope: scope.to_owned(),
                        root: workspace_root.clone(),
                        source: Box::new(LoaderError::UnpinnedModule(path)),
                    });
                }
                source
            }
        };
        pending.extend(source_imports(&parses.get(&source).module));
        modules.insert(name, source);
    }

    let mut needed_std_modules = BTreeSet::new();
    if std_root.is_none() {
        let mut std_pending = BTreeSet::new();
        for (name, source) in &modules {
            if is_std_module(name) {
                std_pending.insert(name.clone());
            } else {
                for imp in source_imports(&parses.get(source).module) {
                    if is_std_module(&imp) {
                        std_pending.insert(imp);
                    }
                }
            }
        }
        if audit {
            for (_, file) in pinned_sources.values() {
                for imp in source_imports(&parses.get(file).module) {
                    if is_std_module(&imp) {
                        std_pending.insert(imp);
                    }
                }
            }
            if std_has_scope && let Some(scope_name) = scope {
                let embedded = embedded_std()?;
                for (name, file) in &embedded.modules {
                    if declares_scope(&parses.get(file).module, scope_name) {
                        std_pending.insert(name.clone());
                    }
                }
            }
        }
        let embedded = embedded_std()?;
        while let Some(name) = std_pending.pop_first() {
            if !needed_std_modules.insert(name.clone()) {
                continue;
            }
            if let Some(pin) = embedded.lock.modules.get(&name) {
                for imp in &pin.imports {
                    if is_std_module(imp) {
                        std_pending.insert(imp.clone());
                    }
                }
            }
        }
    }

    if audit {
        modules.extend(std_sources);
        for (name, (path, file)) in pinned_sources {
            if path != entry_absolute {
                modules.entry(name).or_insert(file);
            }
        }
        // Referee imports must never resolve to the candidate, even under a module alias.
        modules.retain(|_, file| file != &entry_file);
    }
    if std_root.is_none() && !needed_std_modules.is_empty() {
        let embedded = embedded_std()?;
        let mut data_config = DataConfig::for_modules(
            offline,
            modules
                .keys()
                .map(String::as_str)
                .chain(entry_file.module()),
        )?;
        data_config.replay = matches!(mode, LoadMode::Replay | LoadMode::ReadOnly { .. });
        let suggested = if audit
            && std_has_scope
            && let Some(scope_name) = scope
        {
            format!("plumb data fetch {scope_name}")
        } else {
            "plumb data fetch --all".to_owned()
        };
        embedded.load_artifacts_for_modules(
            &needed_std_modules,
            &mut store,
            &data_config,
            &suggested,
            memo.is_some(),
        )?;
    }
    for (name, source) in &mut modules {
        if source == &entry_file || is_std_module(name) || source.id != FileId(0) {
            continue;
        }
        source.id = FileId(workspace_ids.next().ok_or(LoaderError::TooManyModules)?);
    }

    if let Some((root, lock)) = workspace_lock {
        load_artifact_pins(
            &root,
            lock.artifacts.values(),
            &workspace_artifact_kinds,
            None,
            false,
            &mut store,
            memo,
        )?;
    } else {
        libraries.load_artifacts(
            &workspace_root,
            &workspace_artifact_kinds,
            &mut store,
            memo.as_deref_mut(),
        )?;
        let mut refs = BTreeSet::new();
        let sources =
            std::iter::once((entry_file.module().unwrap_or(&entry_file.name), &entry_file))
                .chain(modules.iter().map(|(name, source)| (name.as_str(), source)));
        for (name, source) in sources {
            if is_std_module(name) || source == &entry_file && entry_file.is_std() {
                continue;
            }
            // The checker diagnoses forbidden candidate data declarations before elaboration.
            let paths = record_artifact_refs(
                &workspace_root,
                &parses.get(source).module,
                &mut workspace_artifact_kinds,
                !audit,
            )?;
            library::check_artifacts(name, &paths)?;
            refs.extend(paths);
        }
        for relative in refs {
            if store.sha256_for_path(&relative).is_some() {
                continue;
            }
            let path = match locked_file(&workspace_root, &relative) {
                Ok(path) => path,
                // A missing Lean sidecar is reported by the Lean checker.
                Err(LoaderError::Io { path, source })
                    if source.kind() == io::ErrorKind::NotFound =>
                {
                    if workspace_artifact_kinds.contains_key(&relative) {
                        return Err(LoaderError::MissingDataFile(path));
                    }
                    continue;
                }
                Err(error) => return Err(error),
            };
            let (bytes, digest) = read_artifact(&path, memo.as_deref_mut())?;
            let decoded = validate_artifact(
                &path,
                &bytes,
                workspace_artifact_kinds.get(&relative),
                memo.as_deref_mut().zip(digest.as_deref()),
            )?;
            let sha256 = match digest {
                Some(digest) => {
                    store.insert_verified_path(relative, digest.clone(), bytes);
                    digest
                }
                None => store.insert_hashed(relative, bytes),
            };
            store.keep_fits(&sha256, decoded);
        }
    }
    let inputs_sha256 = hash_inputs(&entry_file, &modules, &store, &std_digests);
    Ok(LoadedProgram {
        parses,
        workspace_root,
        workspace_lock_sha256,
        entry_file,
        modules,
        store,
        std_lock_sha256,
        inputs_sha256,
    })
}

pub fn suggestion<'a>(query: &str, candidates: impl IntoIterator<Item = &'a str>) -> String {
    let query = query.to_lowercase();
    let query_chars: Vec<_> = query.chars().collect();
    let mut ranked: Vec<_> = candidates
        .into_iter()
        .map(|candidate| {
            let lower = candidate.to_lowercase();
            let relevance = if lower == query {
                0
            } else if !query.is_empty()
                && lower.split(['.', '_', '-', '/']).any(|part| part == query)
            {
                1
            } else if !query.is_empty() && lower.contains(&query) {
                2
            } else {
                3
            };
            let mut row: Vec<_> = (0..=query_chars.len()).collect();
            for (i, ch) in lower.chars().enumerate() {
                let mut diagonal = row[0];
                row[0] = i + 1;
                for (j, query_ch) in query_chars.iter().enumerate() {
                    let above = row[j + 1];
                    row[j + 1] = (above + 1)
                        .min(row[j] + 1)
                        .min(diagonal + usize::from(ch != *query_ch));
                    diagonal = above;
                }
            }
            ((relevance, row[query_chars.len()]), candidate)
        })
        .collect();
    ranked.sort_unstable();
    ranked.dedup();
    let Some(&(best, _)) = ranked.first() else {
        return String::new();
    };
    let matches = ranked
        .into_iter()
        .take_while(|(rank, _)| rank.0 == best.0 && (rank.0 < 3 || rank.1 == best.1))
        .take(3)
        .map(|(_, name)| format!("`{name}`"))
        .collect::<Vec<_>>();
    format!("\nhelp: did you mean {}?", matches.join(" or "))
}

pub(crate) fn declares_scope(module: &Module, scope: &str) -> bool {
    module
        .items
        .iter()
        .any(|item| matches!(&item.kind, ItemKind::Scope { name, .. } if name.dotted() == scope))
}

fn verify_locked_closure(
    root: &Path,
    entry: Option<&Path>,
    mut pending: BTreeSet<String>,
    lock: &Lockfile,
    parses: &mut ParseCache,
    ids: &mut std::ops::Range<u32>,
    memo: Option<&mut ArtifactMemo>,
) -> Result<(BTreeMap<String, SourceFile>, MemoryStore), LoaderError> {
    let mut sources = BTreeMap::new();
    let mut kinds = BTreeMap::new();
    let mut refs = BTreeSet::new();
    while let Some(name) = pending.pop_first() {
        if is_std_module(&name) || sources.contains_key(&name) {
            continue;
        }
        let relative = module_path_to_rel_file(&name, None)?;
        let path = root.join(relative);
        if Some(path.as_path()) == entry {
            return Err(LoaderError::RefereeImportsCandidate(name));
        }
        let pin = lock
            .modules
            .get(&name)
            .ok_or(LoaderError::UnpinnedModule(path))?;
        verify_workspace_module_pin(root, &name, pin)?;
        let id = FileId(ids.next().ok_or(LoaderError::TooManyModules)?);
        let (_, source) = verify_module_pin(root, pin, id)?;
        refs.extend(verify_module_refs(
            root, &name, &source, lock, &mut kinds, parses,
        )?);
        pending.extend(source_imports(&parses.get(&source).module));
        sources.insert(name, source);
    }
    let mut store = MemoryStore::default();
    load_artifact_pins(
        root,
        lock.artifacts
            .values()
            .filter(|pin| refs.contains(&pin.path)),
        &kinds,
        None,
        false,
        &mut store,
        memo,
    )?;
    Ok((sources, store))
}

fn find_local_referees(
    root: &Path,
    entry: &Path,
    scope: &str,
    symbols: &UnitSymbols,
) -> Result<BTreeSet<String>, LoaderError> {
    let mut referees = BTreeSet::new();
    for path in plumb_files(root)? {
        if path == entry || !io_at(&path, path.symlink_metadata())?.is_file() {
            continue;
        }
        let relative = path.strip_prefix(root).expect("walked from root");
        let Some(stem) = relative.to_str().and_then(|p| p.strip_suffix(".plumb")) else {
            continue;
        };
        let name = stem.replace(MAIN_SEPARATOR, ".");
        if reject_std_workspace_module(&name, relative).is_err()
            || !module_path_to_rel_file(&name, None).is_ok_and(|p| p == relative)
        {
            continue;
        }
        let bytes = io_at(&path, fs::read(&path))?;
        let Ok(text) = String::from_utf8(bytes) else {
            continue;
        };
        if text.contains(Kw::Scope.as_str()) {
            let file = SourceFile::new(path.to_string_lossy(), text);
            if declares_scope(&symbols.parse(&file).module, scope) {
                referees.insert(name);
            }
        }
    }
    Ok(referees)
}

fn reject_redirected_locked_entry(
    entry_path: &Path,
    entry_absolute: &Path,
) -> Result<(), LoaderError> {
    use std::path::Component;

    let requested = io_at(entry_path, std::path::absolute(entry_path))?;
    if requested == entry_absolute {
        return Ok(());
    }
    for dir in requested.ancestors().skip(1) {
        let relative = requested.strip_prefix(dir).expect("entry ancestor");
        if relative
            .components()
            .all(|part| matches!(part, Component::Normal(_)))
        {
            let lock = dir.join(WORKSPACE_LOCK);
            match lock.symlink_metadata() {
                Ok(_) => {
                    rooted_file(&canonical_root(dir)?, relative)?;
                }
                Err(error) if error.kind() == io::ErrorKind::NotFound => {}
                Err(source) => return Err(LoaderError::Io { path: lock, source }),
            }
        }
    }
    Ok(())
}

fn valid_identifier(segment: &str) -> bool {
    let mut bytes = segment.bytes();
    bytes
        .next()
        .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
        && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

pub fn find_workspace_root_for_file(file_path: &Path) -> Result<PathBuf, LoaderError> {
    let absolute = io_at(file_path, file_path.canonicalize())?;
    if let Some(lock_root) = find_workspace_lock_root(None, &absolute)? {
        return Ok(lock_root);
    }
    if let Some(parent) = absolute.parent() {
        for dir in parent.ancestors() {
            if dir.file_name().and_then(|s| s.to_str()) == Some("std")
                && dir.join("lock.json").exists()
            {
                return canonical_root(dir);
            }
        }
        return canonical_root(parent);
    }
    canonical_root(Path::new("."))
}

fn find_workspace_lock_root(
    explicit_workspace: Option<&Path>,
    entry_absolute: &Path,
) -> Result<Option<PathBuf>, LoaderError> {
    let mut candidates = Vec::new();
    if let Some(ws) = explicit_workspace {
        candidates.push(ws.to_path_buf());
    }
    if let Some(parent) = entry_absolute.parent() {
        for dir in parent.ancestors() {
            if !candidates.iter().any(|p| p == dir) {
                candidates.push(dir.to_path_buf());
            }
        }
    }
    for dir in candidates {
        let path = dir.join(WORKSPACE_LOCK);
        match path.symlink_metadata() {
            Ok(_) => return Ok(Some(dir)),
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(source) => return Err(LoaderError::Io { path, source }),
        }
    }
    Ok(None)
}

fn source_imports(module: &Module) -> impl Iterator<Item = String> {
    module.imports.iter().map(|i| i.path.dotted())
}

fn lake_generated(name: &std::ffi::OsStr) -> bool {
    matches!(name.to_str(), Some(".git" | ".lake"))
        || Path::new(name).extension().is_some_and(|ext| {
            matches!(
                ext.to_str(),
                Some("olean" | "ilean" | "trace" | "c" | "o" | "hash" | "ir")
            )
        })
}

fn lake_metadata(path: &Path) -> bool {
    path.ends_with("lake-manifest.json") || path.ends_with("lean-toolchain")
}

pub(crate) fn lake_source(path: &Path) -> bool {
    path.components()
        .all(|part| !lake_generated(part.as_os_str()))
        && (path.extension().is_some_and(|ext| ext == "lean")
            || path.ends_with("lakefile.toml")
            || lake_metadata(path))
}

fn lake_files(root: &Path, relative: &str) -> Result<BTreeSet<String>, LoaderError> {
    validate_relative(relative)?;
    let base = root.join(relative);
    if Path::new(relative)
        .components()
        .any(|part| lake_generated(part.as_os_str()))
    {
        return Err(LoaderError::InvalidPath(base));
    }
    let canonical = io_at(&base, base.canonicalize())?;
    if canonical
        != root
            .canonicalize()
            .map_err(|source| LoaderError::Io {
                path: root.into(),
                source,
            })?
            .join(relative)
    {
        return Err(LoaderError::InvalidPath(base));
    }
    let mut files = BTreeSet::new();
    let mut pending = vec![base];
    while let Some(dir) = pending.pop() {
        for entry in io_at(&dir, fs::read_dir(&dir))? {
            let entry = io_at(&dir, entry)?;
            let name = entry.file_name();
            if lake_generated(&name) {
                continue;
            }
            let path = entry.path();
            let ty = io_at(&path, entry.file_type())?;
            if ty.is_symlink() {
                return Err(LoaderError::InvalidPath(path));
            }
            if ty.is_dir() {
                pending.push(path)
            } else if lake_source(path.strip_prefix(root).unwrap()) {
                if !ty.is_file() {
                    return Err(LoaderError::InvalidPath(path));
                }
                files.insert(
                    path.strip_prefix(root)
                        .unwrap()
                        .to_str()
                        .ok_or_else(|| LoaderError::InvalidPath(path.clone()))?
                        .replace(MAIN_SEPARATOR, "/"),
                );
            }
        }
    }
    if !["lakefile.lean", "lakefile.toml"]
        .iter()
        .any(|f| files.contains(&format!("{relative}/{f}")))
    {
        return Err(LoaderError::InvalidPath(root.join(relative)));
    }
    Ok(files)
}

fn pinned_source_artifact_refs(
    root: &Path,
    source: &SourceFile,
    parses: &mut ParseCache,
    kinds: &mut BTreeMap<String, ArtifactFormats>,
) -> Result<BTreeSet<String>, LoaderError> {
    // Only an `artifact` declaration or a `lean` method can reference a pinned file.
    // A match in a comment or string simply takes the full parser path.
    if !source.text.contains(Kw::Artifact.as_str()) && !source.text.contains("lean") {
        return Ok(BTreeSet::new());
    }
    record_artifact_refs(
        root,
        locked_declarations(source, &parses.get(source))?,
        kinds,
        true,
    )
}

fn locked_declarations<'a>(
    source: &SourceFile,
    parsed: &'a Parse,
) -> Result<&'a Module, LoaderError> {
    // Error recovery discards the whole declaration, including every file it pins.
    for item in &parsed.module.items {
        if matches!(item.kind, ItemKind::Error)
            && source.slice(item.span).starts_with(Kw::Artifact.as_str())
        {
            let (line, _) = source.line_col(item.span.start);
            return Err(LoaderError::InvalidDataArtifact {
                path: source.name.clone().into(),
                detail: format!("cannot lock malformed artifact declaration on line {line}"),
            });
        }
    }
    Ok(&parsed.module)
}

/// Paths of the data artifacts and Lean sources a workspace module references.
pub(crate) fn module_file_refs(root: &Path, module: &Module) -> Option<BTreeSet<String>> {
    record_artifact_refs(root, module, &mut BTreeMap::new(), true).ok()
}

fn check_provenance_pin(
    root: &Path,
    artifacts: &BTreeMap<String, LockedArtifact>,
    file: &ProvenanceFile,
) -> Result<(), LoaderError> {
    let actual = artifacts
        .values()
        .find(|pin| pin.path == file.path)
        .map_or("missing", |pin| pin.sha256.as_str());
    if actual != file.sha256 {
        return Err(LoaderError::InvalidDataArtifact {
            path: root.join(&file.path),
            detail: format!("expected provenance SHA-256 {}, got {actual}", file.sha256),
        });
    }
    Ok(())
}

fn supplied_files(module: &Module) -> impl Iterator<Item = &ProvenanceFile> {
    module
        .items
        .iter()
        .filter_map(|item| match &item.kind {
            ItemKind::Artifact { pins, .. } => Some(pins),
            _ => None,
        })
        .flatten()
        .filter_map(|pin| pin.node.supplied_file())
}

fn record_artifact_refs(
    root: &Path,
    module: &Module,
    kinds: &mut BTreeMap<String, ArtifactFormats>,
    include_data: bool,
) -> Result<BTreeSet<String>, LoaderError> {
    let mut paths = BTreeSet::new();
    if include_data {
        for file in supplied_files(module) {
            validate_relative(&file.path)?;
            paths.insert(file.path.clone());
        }
    }
    for item in &module.items {
        if let ItemKind::Claim {
            method: Some(method),
            ..
        } = &item.kind
            && method.name.text == "lean"
        {
            match &method.arg {
                Some(
                    plumb_syntax::ast::MethodArg::Str(path)
                    | plumb_syntax::ast::MethodArg::LeanRefute(path),
                ) => {
                    validate_relative(&path.value)?;
                    paths.insert(path.value.clone());
                }
                Some(plumb_syntax::ast::MethodArg::Lake { project, .. }) => {
                    paths.extend(lake_files(root, &project.value)?)
                }
                _ => (),
            }
        }
        if !include_data {
            continue;
        }
        let ItemKind::Artifact { ty, pins, .. } = &item.kind else {
            continue;
        };
        let Some(relative) = pins.iter().find_map(|pin| match &pin.node {
            Pin::From(lit) => Some(lit.value.clone()),
            _ => None,
        }) else {
            continue;
        };
        let kind_name = match &ty {
            Type::Named { name, .. } => name.text.as_str(),
            Type::Unit(_) => "<unit>",
        };
        let kind = match kind_name {
            "Axes" => ArtifactKind::Axes,
            "Table" => ArtifactKind::Table,
            "Matrix" => ArtifactKind::Matrix,
            "FITS" => ArtifactKind::Fits,
            "CSV" => ArtifactKind::Csv,
            _ => {
                return Err(LoaderError::InvalidDataArtifact {
                    path: root.join(&relative),
                    detail: format!("unknown declared artifact kind `{kind_name}`"),
                });
            }
        };
        let options = ArtifactOptions::from_pins(kind, pins).map_err(|detail| {
            LoaderError::InvalidDataArtifact {
                path: root.join(&relative),
                detail,
            }
        })?;
        let formats = kinds
            .entry(relative.clone())
            .or_insert_with(|| ArtifactFormats {
                kind,
                options: BTreeSet::new(),
            });
        if formats.kind != kind
            || (kind != ArtifactKind::Fits
                && !formats.options.is_empty()
                && !formats.options.contains(&options))
        {
            return Err(LoaderError::InvalidDataArtifact {
                path: root.join(&relative),
                detail: format!(
                    "conflicting declared artifact kinds: {:?} and {kind:?}",
                    formats.kind
                ),
            });
        }
        formats.options.insert(options);
        paths.insert(relative);
    }
    Ok(paths)
}

fn read_import(
    root: &Path,
    relative: &Path,
    entry_absolute: &Path,
    entry_file: &SourceFile,
) -> Result<SourceFile, LoaderError> {
    let path = rooted_file(root, relative)?;
    if path == entry_absolute {
        return Ok(entry_file.clone());
    }
    source_file(&path, io_at(&path, fs::read(&path))?)
}

fn hash_inputs(
    entry: &SourceFile,
    modules: &BTreeMap<String, SourceFile>,
    store: &MemoryStore,
    std_digests: &BTreeMap<String, String>,
) -> String {
    use std::fmt::Write as _;

    let mut manifest = String::new();
    // The empty module name identifies the entry.
    for (name, file) in std::iter::once(("", entry))
        .chain(modules.iter().map(|(name, source)| (name.as_str(), source)))
    {
        // Every std source was verified against, or sealed with, the pin it is looked up by.
        let sha256 = match std_digests.get(name) {
            Some(pinned) if is_std_module(name) => pinned.clone(),
            _ => sha256_hex(file.text.as_bytes()),
        };
        writeln!(&mut manifest, "{name} {sha256}").expect("write to String");
    }
    for (path, sha256) in store.path_pins() {
        if path != STD_ARTIFACT_SEAL {
            writeln!(&mut manifest, "artifact {path:?} {sha256}").expect("write to String");
        }
    }
    sha256_hex(manifest.as_bytes())
}

fn canonical_root(path: &Path) -> Result<PathBuf, LoaderError> {
    let path = if path.as_os_str().is_empty() {
        Path::new(".")
    } else {
        path
    };
    let root = io_at(path, path.canonicalize())?;
    if !io_at(&root, root.metadata())?.is_dir() {
        return Err(LoaderError::InvalidPath(root));
    }
    Ok(root)
}

pub(crate) fn validate_relative(relative: &str) -> Result<(), LoaderError> {
    if relative.contains(['\\', ':', '\0'])
        || relative
            .split('/')
            .any(|part| matches!(part, "" | "." | ".."))
    {
        return Err(LoaderError::InvalidPath(PathBuf::from(relative)));
    }
    Ok(())
}

pub(crate) fn locked_file(root: &Path, relative: &str) -> Result<PathBuf, LoaderError> {
    validate_relative(relative)?;
    rooted_file(root, Path::new(relative))
}

fn rooted_file(root: &Path, relative: &Path) -> Result<PathBuf, LoaderError> {
    use std::path::Component;

    if relative.as_os_str().is_empty()
        || relative
            .components()
            .any(|part| !matches!(part, Component::Normal(_)))
    {
        return Err(LoaderError::InvalidPath(relative.to_path_buf()));
    }
    let path = root.join(relative);
    let resolved = io_at(&path, path.canonicalize())?;
    // A module or artifact path must name its file directly within the root.
    if resolved != path {
        return Err(LoaderError::InvalidPath(path));
    }
    require_regular_file(&path)?;
    Ok(path)
}

fn require_regular_file(path: &Path) -> Result<(), LoaderError> {
    if !io_at(path, path.metadata())?.is_file() {
        return Err(LoaderError::InvalidPath(path.to_path_buf()));
    }
    Ok(())
}

fn plumb_files(root: &Path) -> Result<BTreeSet<PathBuf>, LoaderError> {
    let mut files = BTreeSet::new();
    let mut directories = BTreeSet::from([root.to_path_buf()]);
    while let Some(directory) = directories.pop_first() {
        for entry in io_at(&directory, fs::read_dir(&directory))? {
            let entry = io_at(&directory, entry)?;
            let path = entry.path();
            if io_at(&path, entry.file_type())?.is_dir() {
                let name = entry.file_name();
                let bytes = name.as_encoded_bytes();
                // A directory with its own lockfile is a separate workspace.
                if bytes.starts_with(b".")
                    || bytes == b"target"
                    || path.join(WORKSPACE_LOCK).is_file()
                {
                    continue;
                }
                directories.insert(path);
            } else if is_plumb_file(&path) {
                files.insert(path);
            }
        }
    }
    Ok(files)
}

fn is_plumb_file(path: &Path) -> bool {
    path.file_name()
        .is_some_and(|name| name.as_encoded_bytes().ends_with(b".plumb"))
}

fn pin_mismatch(bytes: &[u8], expected_hash: &str, expected_len: u64) -> Option<String> {
    let digest = sha256_hex(bytes);
    let length = bytes.len() as u64;
    (digest != expected_hash || length != expected_len).then(|| pin_label(&digest, length))
}

fn pin_label(digest: &str, length: u64) -> String {
    format!("SHA-256 {digest} and {length} bytes")
}

fn source_file(path: &Path, bytes: Vec<u8>) -> Result<SourceFile, LoaderError> {
    let text = String::from_utf8(bytes).map_err(|source| LoaderError::InvalidUtf8 {
        path: path.to_path_buf(),
        source,
    })?;
    Ok(SourceFile::new(path.to_string_lossy(), text))
}

fn io_at<T>(path: &Path, result: io::Result<T>) -> Result<T, LoaderError> {
    result.map_err(|source| LoaderError::Io {
        path: path.to_path_buf(),
        source,
    })
}
