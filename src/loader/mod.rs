use crate::check::{ArtifactStore, MemoryStore, ParseCache};
use crate::domain::json::{StrictJsonError, parse_json_strict};
use crate::evidence::sha256_hex;
use crate::stdlib::{
    EMBEDDED_STD, EMBEDDED_STD_ARTIFACTS, EMBEDDED_STD_LOCK, STD_ARTIFACT_PREFIX,
    STD_ARTIFACT_SEAL, STD_FILE_ID_BASE as STD_FILE_ID, is_std_module, is_std_source_path,
    std_artifacts, std_modules,
};
use crate::syntax::ast::{ItemKind, Module, Pin, Type};
use crate::syntax::ir::{
    ArtifactKind, ArtifactOptions, AxesArtifact, MatrixArtifact, TableArtifact,
};
use crate::syntax::lexer::Kw;
use crate::syntax::parser::parse;
use crate::syntax::span::{FileId, SourceFile};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, Write};
use std::path::{MAIN_SEPARATOR, Path, PathBuf};
use std::sync::{Arc, OnceLock};
use thiserror::Error;

const LOCK_SCHEMA: &str = "plumb.lock/v1";
const STD_LOCK: &str = "lock.json";
const WORKSPACE_LOCK: &str = "plumb.lock";

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Lockfile {
    pub schema_version: String,
    pub modules: BTreeMap<String, LockedModule>,
    #[serde(default)]
    pub artifacts: BTreeMap<String, LockedArtifact>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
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

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LockedArtifact {
    pub path: String,
    pub sha256: String,
    pub byte_length: u64,
}

#[derive(Debug, Clone)]
pub struct VerifiedLibrary {
    pub(crate) parses: ParseCache,
    pub lockfile: Lockfile,
    pub(crate) lock_bytes: Vec<u8>,
    pub lock_sha256: String,
    pub modules: BTreeMap<String, SourceFile>,
    pub store: MemoryStore,
}

#[derive(Debug, Clone)]
pub struct LoadedProgram {
    pub(crate) parses: ParseCache,
    pub workspace_root: PathBuf,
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
            _ => 2,
        }
    }
}

fn verify_embedded_std_lock() -> Result<Lockfile, LoaderError> {
    let lock: Lockfile = parse_json_strict(EMBEDDED_STD_LOCK.as_bytes(), "embedded std lock")
        .map_err(|e| LoaderError::EmbeddedStdLock(e.to_string()))?;
    if lock.schema_version != LOCK_SCHEMA
        || lock.modules.len() != EMBEDDED_STD.len()
        || lock.artifacts.len() != EMBEDDED_STD_ARTIFACTS.len()
    {
        return Err(LoaderError::EmbeddedStdLock(
            "schema or pin set mismatch".into(),
        ));
    }
    for &(name, path, text) in EMBEDDED_STD {
        if !lock.modules.get(name).is_some_and(|pin| {
            Some(pin.path.as_str()) == path.strip_prefix("std/")
                && pin.byte_length == text.len() as u64
                && pin.sha256 == sha256_hex(text.as_bytes())
        }) {
            return Err(LoaderError::EmbeddedStdLock(name.into()));
        }
    }
    for &(path, text) in EMBEDDED_STD_ARTIFACTS {
        if !lock.artifacts.get(path).is_some_and(|pin| {
            pin.path == path
                && pin.byte_length == text.len() as u64
                && pin.sha256 == sha256_hex(text.as_bytes())
        }) {
            return Err(LoaderError::EmbeddedStdLock(path.into()));
        }
    }
    Ok(lock)
}

/// The compiled-in `std/` bundle, verified and decoded once per process.
pub(crate) struct EmbeddedStd {
    pub(crate) lock_sha256: String,
    pub(crate) modules: BTreeMap<String, SourceFile>,
    pub(crate) parses: ParseCache,
    pub(crate) store: MemoryStore,
    artifact_kinds: BTreeMap<String, ArtifactFormats>,
}

impl EmbeddedStd {
    fn build() -> Result<Self, LoaderError> {
        let lock = verify_embedded_std_lock()?;
        let modules = std_modules();
        let mut parses = ParseCache::default();
        let root = Path::new("std");
        let mut artifact_kinds = BTreeMap::new();
        for source in modules.values() {
            parses.get(source);
            pinned_source_artifact_refs(root, source, &mut parses, &mut artifact_kinds)?;
        }
        let mut store = MemoryStore::default();
        store.pin_path(STD_ARTIFACT_SEAL, "");
        for &(path, text) in EMBEDDED_STD_ARTIFACTS {
            validate_artifact(&root.join(path), text.as_bytes(), artifact_kinds.get(path))?;
            store.insert_path(
                format!("{STD_ARTIFACT_PREFIX}{path}"),
                lock.artifacts[path].sha256.clone(),
                text.as_bytes(),
            );
        }
        Ok(Self {
            lock_sha256: sha256_hex(EMBEDDED_STD_LOCK.as_bytes()),
            modules,
            parses,
            store,
            artifact_kinds,
        })
    }

    /// Bytes identical to an embedded artifact validated under the same declared formats
    /// need no second decode; their digest is the embedded pin's.
    fn validated_artifact(
        &self,
        path: &str,
        formats: Option<&ArtifactFormats>,
        bytes: &[u8],
    ) -> Option<(&str, &Arc<[u8]>)> {
        if self.artifact_kinds.get(path) != formats {
            return None;
        }
        let sha256 = self
            .store
            .sha256_for_path(&format!("{STD_ARTIFACT_PREFIX}{path}"))?;
        let blob = self.store.shared_bytes(sha256)?;
        (**blob == *bytes).then_some((sha256, blob))
    }
}

pub(crate) fn embedded_std() -> Result<&'static EmbeddedStd, LoaderError> {
    static EMBEDDED: OnceLock<Option<EmbeddedStd>> = OnceLock::new();
    match EMBEDDED.get_or_init(|| EmbeddedStd::build().ok()) {
        Some(embedded) => Ok(embedded),
        // The build is deterministic, so rebuilding reproduces the exact refusal.
        None => Err(EmbeddedStd::build()
            .err()
            .expect("embedded std build is deterministic")),
    }
}

pub fn load_and_verify_lockfile(
    root: &Path,
    lock_file_name: &str,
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
    let embedded = is_std.then(|| embedded_std().ok()).flatten();
    let mut parses = embedded.map_or_else(ParseCache::default, |e| e.parses.clone());
    for (name, pin) in &lockfile.modules {
        if is_std {
            module_path_to_rel_file(name, None)?;
        } else {
            verify_workspace_module_pin(&root, name, pin)?;
        }
        let id = FileId(ids.next().ok_or(LoaderError::TooManyModules)?);
        let (path, file, _) = verify_module_pin(
            &root,
            name,
            pin,
            &lockfile,
            &mut artifact_kinds,
            id,
            &mut parses,
        )?;
        if !pinned_paths.insert(path.clone()) {
            return Err(LoaderError::DuplicateModulePath(path));
        }
        modules.insert(name.clone(), file);
    }
    if let Some(path) = plumb_files(&root)?.difference(&pinned_paths).next() {
        return Err(LoaderError::UnpinnedModule(path.clone()));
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
    name: &str,
    pin: &LockedModule,
    lockfile: &Lockfile,
    artifact_kinds: &mut BTreeMap<String, ArtifactFormats>,
    id: FileId,
    parses: &mut ParseCache,
) -> Result<(PathBuf, SourceFile, BTreeSet<String>), LoaderError> {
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
    let mut refs = pinned_source_artifact_refs(root, &file, parses, artifact_kinds)?;
    for artifact in &refs {
        if !lockfile.artifacts.values().any(|pin| &pin.path == artifact) {
            return Err(LoaderError::UnpinnedArtifact {
                module: name.to_string(),
                artifact: artifact.clone(),
            });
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
    Ok((path, file, refs))
}

fn load_artifact_pins<'a>(
    root: &Path,
    pins: impl Iterator<Item = &'a LockedArtifact>,
    artifact_kinds: &BTreeMap<String, ArtifactFormats>,
    embedded: Option<&EmbeddedStd>,
    is_std: bool,
    store: &mut MemoryStore,
) -> Result<(), LoaderError> {
    for pin in pins {
        let path = locked_file(root, &pin.path)?;
        let bytes = io_at(&path, fs::read(&path))?;
        let kind = artifact_kinds.get(&pin.path);
        let key = if is_std {
            format!("{STD_ARTIFACT_PREFIX}{}", pin.path)
        } else {
            pin.path.clone()
        };
        let shared = embedded.and_then(|e| e.validated_artifact(&pin.path, kind, &bytes));
        if shared.is_none() && !lake_metadata(&path) {
            validate_artifact(&path, &bytes, kind)?;
        }
        let mismatch = match shared {
            Some((digest, _)) => (digest != pin.sha256 || bytes.len() as u64 != pin.byte_length)
                .then(|| pin_label(digest, bytes.len() as u64)),
            None => pin_mismatch(&bytes, &pin.sha256, pin.byte_length),
        };
        if let Some(actual) = mismatch {
            return Err(LoaderError::ArtifactHashMismatch {
                path,
                expected: pin_label(&pin.sha256, pin.byte_length),
                actual,
            });
        }
        if shared.is_none() && lake_metadata(&path) {
            validate_artifact(&path, &bytes, kind)?;
        }
        match shared {
            Some((_, blob)) => store.insert_path(key, pin.sha256.clone(), Arc::clone(blob)),
            None => store.insert_path(key, pin.sha256.clone(), bytes),
        }
    }
    Ok(())
}

pub(crate) fn add_embedded_std_artifacts(
    store: &mut MemoryStore,
    modules: &BTreeMap<String, SourceFile>,
    parses: &mut ParseCache,
) -> Result<(), LoaderError> {
    let root = Path::new("std");
    let mut kinds = BTreeMap::new();
    for source in modules.values() {
        pinned_source_artifact_refs(root, source, parses, &mut kinds)?;
    }
    store.pin_path(STD_ARTIFACT_SEAL, "");
    for (path, bytes) in std_artifacts() {
        validate_artifact(&root.join(&path), &bytes, kinds.get(&path))?;
        store.insert_path(
            format!("{STD_ARTIFACT_PREFIX}{path}"),
            sha256_hex(&bytes),
            bytes,
        );
    }
    Ok(())
}

#[derive(PartialEq)]
struct ArtifactFormats {
    kind: ArtifactKind,
    options: BTreeSet<ArtifactOptions>,
}

fn validate_artifact(
    path: &Path,
    bytes: &[u8],
    format: Option<&ArtifactFormats>,
) -> Result<(), LoaderError> {
    crate::domain::data::reject_lfs_pointer(bytes).map_err(|e| {
        LoaderError::InvalidDataArtifact {
            path: path.into(),
            detail: e.to_string(),
        }
    })?;
    let label = path.to_string_lossy();
    let kind = format.map(|f| f.kind);
    let result = match kind {
        Some(ArtifactKind::Csv | ArtifactKind::Fits) => {
            format.unwrap().options.iter().try_for_each(|option| {
                match option {
                    ArtifactOptions::Csv(cfg) => {
                        crate::domain::data::csv::decode(bytes, cfg).map(|_| ())
                    }
                    ArtifactOptions::Fits(cfg) => {
                        crate::domain::data::fits::decode_with(bytes, cfg).map(|_| ())
                    }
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
    result.map_err(|detail| LoaderError::InvalidDataArtifact {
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
    let root = canonical_root(root)?;
    let mut modules = BTreeMap::new();
    let mut artifact_kinds = BTreeMap::new();
    for path in plumb_files(&root)? {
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
        let module = parse(&source).module;
        let mod_artifacts: Vec<_> =
            record_artifact_refs(&root, &module, &mut artifact_kinds, true)?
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
                imports: source_imports(&module).collect(),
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
        validate_artifact(&path, &bytes, kind)?;
        artifacts.insert(
            relative.clone(),
            LockedArtifact {
                path: relative,
                sha256: sha256_hex(&bytes),
                byte_length: bytes.len() as u64,
            },
        );
    }
    Ok(Lockfile {
        schema_version: LOCK_SCHEMA.into(),
        modules,
        artifacts,
    })
}

pub fn check_lockfile_up_to_date(
    root: &Path,
    lock_file_name: &str,
    module_prefix: Option<&str>,
) -> Result<Lockfile, LoaderError> {
    let root_canon = canonical_root(root)?;
    let verified = load_and_verify_lockfile(&root_canon, lock_file_name)?;
    let expected =
        generate_lockfile_with_existing(&root_canon, module_prefix, Some(&verified.lockfile))?;
    if verified.lockfile != expected {
        return Err(LoaderError::LockfileOutOfDate(
            root_canon.join(lock_file_name),
        ));
    }
    Ok(verified.lockfile)
}

pub fn write_lockfile_atomic(
    root: &Path,
    lock_file_name: &str,
    module_prefix: Option<&str>,
) -> Result<Lockfile, LoaderError> {
    let root_canon = canonical_root(root)?;
    let existing = load_existing_lockfile(&root_canon, lock_file_name)?;
    let lock = generate_lockfile_with_existing(&root_canon, module_prefix, existing.as_ref())?;
    let final_path = root_canon.join(lock_file_name);
    let tmp_path = root_canon.join(format!(".{lock_file_name}.{}.tmp", std::process::id()));
    let mut bytes = serde_json::to_vec_pretty(&lock).map_err(|source| {
        LoaderError::StrictJson(StrictJsonError::Syntax {
            path: final_path.display().to_string(),
            source,
        })
    })?;
    bytes.push(b'\n');
    let write_res = (|| -> Result<(), LoaderError> {
        let mut f = io_at(&tmp_path, fs::File::create(&tmp_path))?;
        io_at(&tmp_path, f.write_all(&bytes))?;
        io_at(&tmp_path, f.sync_all())?;
        io_at(&final_path, fs::rename(&tmp_path, &final_path))?;
        Ok(())
    })();
    if let Err(err) = write_res {
        let _ = fs::remove_file(&tmp_path);
        return Err(err);
    }
    Ok(lock)
}

fn load_existing_lockfile(
    root_canon: &Path,
    lock_file_name: &str,
) -> Result<Option<Lockfile>, LoaderError> {
    let candidate = root_canon.join(lock_file_name);
    match candidate.symlink_metadata() {
        Ok(_) => {
            let lock_path = locked_file(root_canon, lock_file_name)?;
            let bytes = io_at(&lock_path, fs::read(&lock_path))?;
            let lock: Lockfile = parse_json_strict(&bytes, &lock_path.to_string_lossy())?;
            if lock.schema_version != LOCK_SCHEMA {
                return Err(LoaderError::SchemaVersion(lock.schema_version));
            }
            Ok(Some(lock))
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
    load_library(entry_path, workspace_root, std_root, false, None, locked)
}

pub fn load_audit_program(
    entry_path: &Path,
    std_root: Option<&Path>,
    scope: Option<&str>,
    locked: bool,
) -> Result<LoadedProgram, LoaderError> {
    load_library(entry_path, None, std_root, true, scope, locked)
}

fn load_library(
    entry_path: &Path,
    workspace_root: Option<&Path>,
    std_root: Option<&Path>,
    external_audit: bool,
    requested_scope: Option<&str>,
    locked: bool,
) -> Result<LoadedProgram, LoaderError> {
    let entry_absolute = io_at(entry_path, entry_path.canonicalize())?;
    if locked {
        reject_redirected_locked_entry(entry_path, &entry_absolute)?;
    }
    let explicit_workspace = workspace_root.map(canonical_root).transpose()?;
    let lock_root = find_workspace_lock_root(explicit_workspace.as_deref(), &entry_absolute)?;
    let workspace_root = explicit_workspace
        .or_else(|| lock_root.clone())
        .or_else(|| entry_absolute.parent().map(Path::to_path_buf))
        .ok_or_else(|| LoaderError::InvalidPath(entry_absolute.clone()))?;
    let std_root = std_root.map(canonical_root).transpose()?;
    let workspace_lock = if locked
        && !std_root
            .as_ref()
            .is_some_and(|r| entry_absolute.starts_with(r))
    {
        let root = lock_root.unwrap_or_else(|| workspace_root.clone());
        let lock = load_existing_lockfile(&root, WORKSPACE_LOCK)?
            .ok_or_else(|| LoaderError::MissingWorkspaceLock(root.join(WORKSPACE_LOCK)))?;
        Some((root, lock))
    } else {
        None
    };
    let (mut std_sources, std_entry, mut store, std_lock_sha256, mut parses) =
        match std_root.as_deref() {
            Some(root) => {
                let mut library = load_and_verify_lockfile(root, STD_LOCK)?;
                let entry = if let Ok(relative) = entry_absolute.strip_prefix(root) {
                    let (name, pin) = library
                        .lockfile
                        .modules
                        .iter()
                        .find(|(_, pin)| Path::new(&pin.path) == relative)
                        .ok_or_else(|| LoaderError::UnpinnedModule(entry_absolute.clone()))?;
                    let source = library.modules.get_mut(name).expect("verified module pin");
                    source.id = FileId(0);
                    source.name = format!("std/{}", pin.path);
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
            let (path, file, _) = verify_module_pin(
                root,
                name,
                pin,
                lock,
                &mut workspace_artifact_kinds,
                id,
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
    let entry_file = if let Some(entry) = std_entry {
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

        let mut file = if workspace_lock.is_some() {
            pinned_sources
                .values()
                .find(|(path, _)| *path == entry_absolute)
                .map(|(_, file)| file.clone())
                .ok_or_else(|| LoaderError::UnpinnedModule(entry_absolute.clone()))?
        } else {
            require_regular_file(&entry_absolute)?;
            let bytes = io_at(&entry_absolute, fs::read(&entry_absolute))?;
            source_file(entry_path, bytes)?
        };
        let module = entry_name.replace(MAIN_SEPARATOR, ".");
        if module_path_to_rel_file(&module, None)
            .is_ok_and(|path| path == Path::new(relative.as_ref()))
        {
            file.workspace_module = Some(module);
        }
        file.name = relative.into_owned();
        file
    };

    let entry_parse = parses.get(&entry_file);
    let entry = &entry_parse.module;
    let inline_scope = entry.items.iter().find_map(|item| match &item.kind {
        ItemKind::Audit { scope, .. } => Some(scope.dotted()),
        _ => None,
    });
    let audit = external_audit || inline_scope.is_some();
    let scope = requested_scope.or(inline_scope.as_deref());
    let mut pending: BTreeSet<_> = entry.imports.iter().map(|i| i.path.dotted()).collect();
    if std_sources.contains_key("std.core") {
        pending.insert("std.core".to_string());
    }
    let mut std_has_scope = false;
    if audit {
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
        let mut load = || -> Result<(), LoaderError> {
            let roots = find_local_referees(root, &entry_absolute, scope)?;
            if roots.is_empty() {
                if !is_std_module(scope) && root.join(WORKSPACE_LOCK).exists() {
                    return Err(LoaderError::MissingLocalScope(scope.to_owned()));
                }
                return Ok(());
            }
            let lock = load_existing_lockfile(root, WORKSPACE_LOCK)?
                .ok_or_else(|| LoaderError::MissingWorkspaceLock(root.join(WORKSPACE_LOCK)))?;
            let (sources, artifacts) = verify_local_referee(
                root,
                &entry_absolute,
                roots,
                &lock,
                &mut parses,
                &mut workspace_ids,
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
                let source = read_import(&workspace_root, &relative, &entry_absolute, &entry_file)?;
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
        )?;
    } else {
        let mut refs = BTreeSet::new();
        let sources = std::iter::once(("", &entry_file))
            .chain(modules.iter().map(|(name, source)| (name.as_str(), source)));
        for (name, source) in sources {
            if is_std_module(name) || source == &entry_file && is_std_source_path(&source.name) {
                continue;
            }
            // The checker diagnoses forbidden candidate data declarations before elaboration.
            refs.extend(record_artifact_refs(
                &workspace_root,
                &parses.get(source).module,
                &mut workspace_artifact_kinds,
                !audit,
            )?);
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
            let bytes = io_at(&path, fs::read(&path))?;
            validate_artifact(&path, &bytes, workspace_artifact_kinds.get(&relative))?;
            store.insert_path(relative, sha256_hex(&bytes), bytes);
        }
    }
    let inputs_sha256 = hash_inputs(&entry_file, &modules, &store);
    Ok(LoadedProgram {
        parses,
        workspace_root,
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

fn declares_scope(module: &Module, scope: &str) -> bool {
    module
        .items
        .iter()
        .any(|item| matches!(&item.kind, ItemKind::Scope { name, .. } if name.dotted() == scope))
}

fn verify_local_referee(
    root: &Path,
    entry: &Path,
    mut pending: BTreeSet<String>,
    lock: &Lockfile,
    parses: &mut ParseCache,
    ids: &mut std::ops::Range<u32>,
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
        if path == entry {
            return Err(LoaderError::RefereeImportsCandidate(name));
        }
        let pin = lock
            .modules
            .get(&name)
            .ok_or(LoaderError::UnpinnedModule(path))?;
        verify_workspace_module_pin(root, &name, pin)?;
        let id = FileId(ids.next().ok_or(LoaderError::TooManyModules)?);
        let (_, source, artifacts) =
            verify_module_pin(root, &name, pin, lock, &mut kinds, id, parses)?;
        refs.extend(artifacts);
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
    )?;
    Ok((sources, store))
}

fn find_local_referees(
    root: &Path,
    entry: &Path,
    scope: &str,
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
            if declares_scope(&parse(&file).module, scope) {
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
    record_artifact_refs(root, &parses.get(source).module, kinds, true)
}

fn record_artifact_refs(
    root: &Path,
    module: &Module,
    kinds: &mut BTreeMap<String, ArtifactFormats>,
    include_data: bool,
) -> Result<BTreeSet<String>, LoaderError> {
    let mut paths = BTreeSet::new();
    for item in &module.items {
        if let ItemKind::Claim { method, .. } = &item.kind
            && method.name.text == "lean"
        {
            match &method.arg {
                Some(
                    crate::syntax::ast::MethodArg::Str(path)
                    | crate::syntax::ast::MethodArg::LeanRefute(path),
                ) => {
                    validate_relative(&path.value)?;
                    paths.insert(path.value.clone());
                }
                Some(crate::syntax::ast::MethodArg::Lake { project, .. }) => {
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
) -> String {
    use std::fmt::Write as _;

    let mut manifest = String::new();
    // The empty module name identifies the entry.
    for (name, file) in std::iter::once(("", entry))
        .chain(modules.iter().map(|(name, source)| (name.as_str(), source)))
    {
        let sha256 = sha256_hex(file.text.as_bytes());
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
                if bytes.starts_with(b".") || bytes == b"target" {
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check::ArtifactStore;
    use std::fmt::Debug;
    use tempfile::TempDir;

    const CORE: &[u8] = b"-- import ignored\r\n";
    const DATA: &[u8] = b"\x00\xff\x0a\x0d";
    const TABLE: &[u8] = br#"{"schema_version":"plumb.table/v1","id":"example","axis_manifest_sha256":"","columns":[],"rows":[]}"#;

    fn write(root: &Path, relative: &str, bytes: &[u8]) -> PathBuf {
        let path = root.join(relative);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, bytes).unwrap();
        path
    }

    #[test]
    fn unused_lean_module_still_requires_its_sidecar_pin() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        write(
            root,
            "core.plumb",
            b"-- artifact-like words and lean in a comment\n",
        );
        write(
            root,
            "proofs.plumb",
            b"claim identity: 1 == 1 by lean \"proof.cert\"\n",
        );
        write(root, "proof.cert", b"-- exact sidecar bytes\n");
        let mut lock = generate_lockfile(root).unwrap();
        write_lock(root, &lock);
        load_and_verify_lockfile(root, STD_LOCK).unwrap();

        lock.modules
            .get_mut("std.proofs")
            .unwrap()
            .artifacts
            .clear();
        lock.artifacts.remove("proof.cert").unwrap();
        write_lock(root, &lock);
        assert!(matches!(
            refusal(load_and_verify_lockfile(root, STD_LOCK)),
            LoaderError::UnpinnedArtifact { module, artifact }
                if module == "std.proofs" && artifact == "proof.cert"
        ));
    }

    #[test]
    fn embedded_lock_pins_every_module_and_artifact() {
        verify_embedded_std_lock().unwrap();
    }

    fn embedded_std_copy() -> (TempDir, PathBuf) {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path().join("std");
        for &(_, path, text) in EMBEDDED_STD {
            write(dir.path(), path, text.as_bytes());
        }
        for &(path, text) in EMBEDDED_STD_ARTIFACTS {
            write(&root, path, text.as_bytes());
        }
        write(&root, STD_LOCK, EMBEDDED_STD_LOCK.as_bytes());
        (dir, root)
    }

    fn json_artifact() -> (&'static str, &'static str) {
        *EMBEDDED_STD_ARTIFACTS
            .iter()
            .find(|(path, _)| path.ends_with(".table.json"))
            .unwrap()
    }

    #[test]
    fn repeated_std_loads_share_the_cached_embedded_bundle() {
        let embedded = embedded_std().unwrap();
        let workspace = tempfile::tempdir().unwrap();
        let entry = write(workspace.path(), "main.plumb", b"import std.core\n");
        let first = load_program(&entry, None, None).unwrap();
        let second = load_program(&entry, None, None).unwrap();
        assert_eq!(
            first.std_lock_sha256,
            sha256_hex(EMBEDDED_STD_LOCK.as_bytes())
        );
        assert_eq!(first.std_lock_sha256, second.std_lock_sha256);
        assert_eq!(first.inputs_sha256, second.inputs_sha256);
        assert_eq!(first.store.path_pins(), second.store.path_pins());

        let (_dir, root) = embedded_std_copy();
        let mut disk = load_and_verify_lockfile(&root, STD_LOCK).unwrap();
        assert_eq!(disk.lock_sha256, first.std_lock_sha256);
        assert_eq!(disk.store.path_pins(), embedded.store.path_pins());
        let (mut a, mut b) = (first.parses.clone(), second.parses.clone());
        let mut cached = embedded.parses.clone();
        for (name, source) in &embedded.modules {
            let parsed = cached.get(source);
            assert!(Arc::ptr_eq(&parsed, &a.get(source)), "{name}");
            assert!(Arc::ptr_eq(&parsed, &b.get(source)), "{name}");
            assert!(Arc::ptr_eq(&parsed, &disk.parses.get(&disk.modules[name])));
        }
        for sha256 in embedded
            .store
            .path_pins()
            .values()
            .filter(|s| !s.is_empty())
        {
            let blob = embedded.store.shared_bytes(sha256).unwrap();
            for store in [&first.store, &second.store, &disk.store] {
                assert!(Arc::ptr_eq(blob, store.shared_bytes(sha256).unwrap()));
            }
        }
    }

    #[test]
    fn tampered_on_disk_std_is_never_masked_by_the_embedded_cache() {
        embedded_std().unwrap();
        let (_dir, root) = embedded_std_copy();
        let load = || refusal(load_and_verify_lockfile(&root, STD_LOCK));

        write(&root, STD_LOCK, &EMBEDDED_STD_LOCK.as_bytes()[1..]);
        assert!(matches!(load(), LoaderError::StrictJson(_)));
        let mut lock: Lockfile = serde_json::from_str(EMBEDDED_STD_LOCK).unwrap();
        lock.modules.get_mut("std.core").unwrap().sha256 = sha256_hex(b"");
        write(&root, STD_LOCK, &serde_json::to_vec(&lock).unwrap());
        assert!(matches!(
            load(),
            LoaderError::ModuleHashMismatch { path, .. } if path.ends_with("core.plumb")
        ));
        let (artifact, text) = json_artifact();
        let mut lock: Lockfile = serde_json::from_str(EMBEDDED_STD_LOCK).unwrap();
        lock.artifacts.get_mut(artifact).unwrap().sha256 = sha256_hex(b"");
        write(&root, STD_LOCK, &serde_json::to_vec(&lock).unwrap());
        assert!(matches!(
            load(),
            LoaderError::ArtifactHashMismatch { path, .. } if path.ends_with(artifact)
        ));
        write(&root, STD_LOCK, EMBEDDED_STD_LOCK.as_bytes());

        let core = root.join("core.plumb");
        let core_text = fs::read(&core).unwrap();
        fs::write(&core, [&core_text[..], b"\n"].concat()).unwrap();
        assert!(matches!(
            load(),
            LoaderError::ModuleHashMismatch { path, .. } if path.ends_with("core.plumb")
        ));
        fs::write(&core, &core_text).unwrap();

        write(&root, artifact, format!("{text} ").as_bytes());
        assert!(matches!(
            load(),
            LoaderError::ArtifactHashMismatch { path, .. } if path.ends_with(artifact)
        ));
        write(&root, artifact, &text.as_bytes()[1..]);
        assert!(matches!(
            load(),
            LoaderError::InvalidDataArtifact { path, .. } if path.ends_with(artifact)
        ));
        write(&root, artifact, text.as_bytes());

        let stray = write(&root, "astronomy/stray.plumb", b"");
        let expected = stray.canonicalize().unwrap();
        assert!(matches!(load(), LoaderError::UnpinnedModule(path) if path == expected));
        fs::remove_file(stray).unwrap();
        load_and_verify_lockfile(&root, STD_LOCK).unwrap();
    }

    fn write_lock(root: &Path, lock: &Lockfile) -> Vec<u8> {
        let mut bytes = serde_json::to_vec_pretty(lock).unwrap();
        bytes.extend_from_slice(b"\r\n");
        write(root, "lock.json", &bytes);
        bytes
    }

    fn library() -> (TempDir, Lockfile) {
        let dir = tempfile::tempdir().unwrap();
        write(dir.path(), "core.plumb", CORE);
        write(
            dir.path(),
            "astronomy/ladder/parallax.plumb",
            b"-- import comment.ignored\nimport std.core -- a real import\n",
        );
        write(dir.path(), "data/raw.bin", DATA);
        let mut lock = generate_lockfile(dir.path()).unwrap();
        lock.modules.get_mut("std.core").unwrap().artifacts = vec!["observations".into()];
        lock.artifacts.insert(
            "observations".into(),
            LockedArtifact {
                path: "data/raw.bin".into(),
                sha256: sha256_hex(DATA),
                byte_length: DATA.len() as u64,
            },
        );
        (dir, lock)
    }

    fn refusal<T: Debug>(result: Result<T, LoaderError>) -> LoaderError {
        let error = result.unwrap_err();
        assert_eq!(error.exit_code(), 2, "{error}");
        error
    }

    const LAKE_MANIFEST: &[u8] = br#"{"version":"1.3.0","packages":[]}"#;
    const LEAN_TOOLCHAIN: &[u8] = b"leanprover/lean4:v4.36.0\n";

    fn lake_project() -> TempDir {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        write(root, "main.plumb", b"claim identity : 1 == 1 by lean theorem Demo.identity from lake \"formal\" module Demo\n");
        write(root, "formal/lakefile.toml", b"name = \"formal\"");
        write(
            root,
            "formal/Demo.lean",
            b"theorem Demo.identity : True := trivial",
        );
        write(root, "formal/lake-manifest.json", LAKE_MANIFEST);
        write(root, "formal/lean-toolchain", LEAN_TOOLCHAIN);
        dir
    }

    #[test]
    fn lake_lock_pins_sources_and_metadata_only() {
        let dir = lake_project();
        for file in [
            "formal/.git/hooks/Demo.lean",
            "formal/.lake/build/lib/lean/Demo.olean",
            "formal/.lake/packages/dep/Dep.lean",
            "formal/.lake/packages/dep/lake-manifest.json",
            "formal/sub/.lake/Build.lean",
            "formal/sub/Demo.olean",
            "formal/sub/Demo.ilean",
            "formal/sub/Demo.trace",
            "formal/sub/Demo.c",
            "formal/sub/Demo.o",
            "formal/sub/Demo.hash",
        ] {
            write(dir.path(), file, b"ignored");
        }
        let lock = write_lockfile_atomic(dir.path(), WORKSPACE_LOCK, None).unwrap();
        assert_eq!(
            lock.artifacts
                .keys()
                .map(String::as_str)
                .collect::<Vec<_>>(),
            [
                "formal/Demo.lean",
                "formal/lake-manifest.json",
                "formal/lakefile.toml",
                "formal/lean-toolchain"
            ],
        );
        check_lockfile_up_to_date(dir.path(), WORKSPACE_LOCK, None).unwrap();
        for (file, before, after) in [
            (
                "formal/lake-manifest.json",
                LAKE_MANIFEST,
                br#"{"version":"1.3.1","packages":[]}"#.as_slice(),
            ),
            (
                "formal/lean-toolchain",
                LEAN_TOOLCHAIN,
                b"leanprover/lean4:v4.33.1\n".as_slice(),
            ),
        ] {
            let path = write(dir.path(), file, after).canonicalize().unwrap();
            assert!(matches!(
                refusal(check_lockfile_up_to_date(dir.path(), WORKSPACE_LOCK, None)),
                LoaderError::ArtifactHashMismatch { path: p, .. } if p == path
            ));
            write(dir.path(), file, before);
        }
    }

    #[test]
    fn lake_lock_refuses_invalid_metadata() {
        let dir = lake_project();
        for manifest in [
            r#"{"version":"1.3.0","version":"1.3.1","packages":[]}"#,
            r#"{"version":"1.3.0","packages":null}"#,
            r#"{"version":"1.3.0","packagesDir":"/external","packages":[]}"#,
            r#"{"version":"1.3.0","packages":[{"name":"dep"},{"name":"dep"}]}"#,
            r#"{"version":"1.3.0","packages":[{"name":"dep","dir":"../external"}]}"#,
            r#"{"version":"1.3.0","packages":[{"name":"dep","dir":".git/dep"}]}"#,
            r#"{"version":"1.3.0","packages":[{"name":"dep","dir":"C:\\external"}]}"#,
            r#"{"version":"1.3.0","packages":[{"name":"dep","packagesDir":"nul\u0000byte"}]}"#,
        ] {
            write(dir.path(), "formal/lake-manifest.json", manifest.as_bytes());
            assert!(
                matches!(
                    refusal(write_lockfile_atomic(dir.path(), WORKSPACE_LOCK, None)),
                    LoaderError::InvalidDataArtifact { .. }
                ),
                "{manifest}"
            );
        }
        write(
            dir.path(),
            "formal/lake-manifest.json",
            br#"{"version":"1.3.0","future":true,"packages":[{"name":"dep","future":{}}]}"#,
        );
        write_lockfile_atomic(dir.path(), WORKSPACE_LOCK, None).unwrap();
        for toolchain in [
            b"".as_slice(),
            b"\xff",
            b"../toolchain",
            b"v4.36.0\nv4.33.1",
            b"v4.36.0\0",
        ] {
            write(dir.path(), "formal/lean-toolchain", toolchain);
            assert!(matches!(
                refusal(write_lockfile_atomic(dir.path(), WORKSPACE_LOCK, None)),
                LoaderError::InvalidDataArtifact { .. }
            ));
        }
    }

    #[cfg(unix)]
    #[test]
    fn lake_manifest_refuses_symlinked_package_directory() {
        let dir = lake_project();
        let formal = dir.path().join("formal");
        fs::create_dir(formal.join(".lake")).unwrap();
        std::os::unix::fs::symlink(dir.path(), formal.join(".lake/packages")).unwrap();
        write(
            &formal,
            "lake-manifest.json",
            br#"{"version":"1.3.0","packagesDir":".lake/packages"}"#,
        );
        assert!(matches!(
            refusal(write_lockfile_atomic(dir.path(), WORKSPACE_LOCK, None)),
            LoaderError::InvalidDataArtifact { detail, .. } if detail.contains("symlink")
        ));
    }

    #[test]
    fn verifies_exact_lock_source_and_artifact_bytes() {
        let (root, lock) = library();
        let lock_bytes = write_lock(root.path(), &lock);
        let verified = load_and_verify_lockfile(root.path(), "lock.json").unwrap();

        assert_eq!(verified.lockfile, lock);
        assert_eq!(verified.lock_sha256, sha256_hex(&lock_bytes));
        let core = &verified.modules["std.core"];
        assert_eq!(core.text.as_bytes(), CORE);
        assert_eq!(core.id, FileId(STD_FILE_ID + 1));
        assert_eq!(lock.modules["std.core"].sha256, sha256_hex(CORE));
        assert_eq!(lock.modules["std.core"].byte_length, CORE.len() as u64);
        let parallax = &lock.modules["std.astronomy.ladder.parallax"];
        assert_eq!(parallax.path, "astronomy/ladder/parallax.plumb");
        assert_eq!(parallax.imports, ["std.core"]);
        assert_eq!(parallax.revision, 1);
        assert_eq!(parallax.supersedes, None);
        assert_eq!(verified.store.bytes(&sha256_hex(DATA)), Some(DATA));
    }

    #[test]
    fn refuses_module_and_artifact_bytes_or_lengths_that_disagree_with_pins() {
        let (root, mut lock) = library();
        write_lock(root.path(), &lock);
        let mut changed_core = CORE.to_vec();
        changed_core[3] = b'I';
        write(root.path(), "core.plumb", &changed_core);
        assert!(matches!(
            refusal(load_and_verify_lockfile(root.path(), "lock.json")),
            LoaderError::ModuleHashMismatch { .. }
        ));

        write(root.path(), "core.plumb", CORE);
        write(root.path(), "data/raw.bin", b"\xff\x00\x0a\x0d");
        assert!(matches!(
            refusal(load_and_verify_lockfile(root.path(), "lock.json")),
            LoaderError::ArtifactHashMismatch { .. }
        ));

        write(root.path(), "data/raw.bin", DATA);
        lock.modules.get_mut("std.core").unwrap().byte_length -= 1;
        write_lock(root.path(), &lock);
        assert!(matches!(
            refusal(load_and_verify_lockfile(root.path(), "lock.json")),
            LoaderError::ModuleHashMismatch { .. }
        ));
        lock.modules.get_mut("std.core").unwrap().byte_length += 1;
        lock.artifacts.get_mut("observations").unwrap().byte_length += 1;
        write_lock(root.path(), &lock);
        assert!(matches!(
            refusal(load_and_verify_lockfile(root.path(), "lock.json")),
            LoaderError::ArtifactHashMismatch { .. }
        ));
    }

    #[test]
    fn refuses_unpinned_sources_and_artifact_references() {
        let (root, mut lock) = library();
        write_lock(root.path(), &lock);
        let stray = write(root.path(), "astronomy/stray.plumb", b"");
        let expected = stray.canonicalize().unwrap();
        assert!(matches!(
            refusal(load_and_verify_lockfile(root.path(), "lock.json")),
            LoaderError::UnpinnedModule(path) if path == expected
        ));

        fs::remove_file(stray).unwrap();
        lock.artifacts.clear();
        write_lock(root.path(), &lock);
        assert!(matches!(
            refusal(load_and_verify_lockfile(root.path(), "lock.json")),
            LoaderError::UnpinnedArtifact { module, artifact }
                if module == "std.core" && artifact == "observations"
        ));
    }

    #[test]
    fn refuses_duplicate_and_unknown_keys_at_any_lockfile_level() {
        let (root, lock) = library();
        let json = serde_json::to_string(&lock).unwrap();
        let duplicate = json.replacen("\"revision\":1", "\"revision\":1,\"revision\":1", 1);
        write(root.path(), "lock.json", duplicate.as_bytes());
        assert!(matches!(
            refusal(load_and_verify_lockfile(root.path(), "lock.json")),
            LoaderError::StrictJson(StrictJsonError::DuplicateKey { key, .. })
                if key == "revision"
        ));

        for unknown in [
            format!("{{\"unknown\":1,{}", &json[1..]),
            json.replacen("\"revision\":1", "\"revision\":1,\"unknown\":1", 1),
            json.replace("\"data/raw.bin\",", "\"data/raw.bin\",\"unknown\":1,"),
        ] {
            write(root.path(), "lock.json", unknown.as_bytes());
            assert!(matches!(
                refusal(load_and_verify_lockfile(root.path(), "lock.json")),
                LoaderError::StrictJson(StrictJsonError::Syntax { source, .. })
                    if source.to_string().contains("unknown field")
            ));
        }
    }

    #[test]
    fn refuses_unsupported_schema_missing_files_and_invalid_utf8() {
        let (root, mut lock) = library();
        lock.schema_version = "plumb.lock/v99".into();
        write_lock(root.path(), &lock);
        assert!(matches!(
            refusal(load_and_verify_lockfile(root.path(), "lock.json")),
            LoaderError::SchemaVersion(_)
        ));

        lock.schema_version = LOCK_SCHEMA.into();
        write_lock(root.path(), &lock);
        assert!(matches!(
            refusal(load_and_verify_lockfile(root.path(), "missing.json")),
            LoaderError::Io { source, .. } if source.kind() == io::ErrorKind::NotFound
        ));
        fs::remove_file(root.path().join("core.plumb")).unwrap();
        assert!(matches!(
            refusal(load_and_verify_lockfile(root.path(), "lock.json")),
            LoaderError::Io { source, .. } if source.kind() == io::ErrorKind::NotFound
        ));

        write(root.path(), "core.plumb", b"\xff");
        let pin = lock.modules.get_mut("std.core").unwrap();
        pin.sha256 = sha256_hex(b"\xff");
        pin.byte_length = 1;
        write_lock(root.path(), &lock);
        assert!(matches!(
            refusal(load_and_verify_lockfile(root.path(), "lock.json")),
            LoaderError::InvalidUtf8 { .. }
        ));
    }

    #[test]
    fn refuses_lock_module_and_artifact_path_traversal() {
        let (root, mut lock) = library();
        for path in [
            "../escape.plumb",
            "astronomy/../core.plumb",
            "/escape.plumb",
            r"C:\escape.plumb",
        ] {
            assert!(matches!(
                refusal(load_and_verify_lockfile(root.path(), path)),
                LoaderError::InvalidPath(_)
            ));
            lock.modules.get_mut("std.core").unwrap().path = path.into();
            write_lock(root.path(), &lock);
            assert!(matches!(
                refusal(load_and_verify_lockfile(root.path(), "lock.json")),
                LoaderError::InvalidPath(_)
            ));
        }
        lock.modules.get_mut("std.core").unwrap().path = "core.plumb".into();
        lock.artifacts.get_mut("observations").unwrap().path = "../escape.bin".into();
        write_lock(root.path(), &lock);
        assert!(matches!(
            refusal(load_and_verify_lockfile(root.path(), "lock.json")),
            LoaderError::InvalidPath(_)
        ));
    }

    #[cfg(unix)]
    #[test]
    fn refuses_symlink_escape_even_when_the_target_bytes_match() {
        use std::os::unix::fs::symlink;

        let (root, lock) = library();
        write_lock(root.path(), &lock);
        let outside = tempfile::tempdir().unwrap();
        let outside_source = write(outside.path(), "core.plumb", CORE);
        let source = root.path().join("core.plumb");
        fs::remove_file(&source).unwrap();
        symlink(outside_source, source).unwrap();
        assert!(matches!(
            refusal(load_and_verify_lockfile(root.path(), "lock.json")),
            LoaderError::InvalidPath(_)
        ));
    }

    #[test]
    fn module_names_map_to_one_file_and_reject_invalid_paths() {
        assert_eq!(
            module_path_to_rel_file("std.astronomy.ladder.parallax", Some("std")).unwrap(),
            Path::new("astronomy/ladder").join("parallax.plumb")
        );
        assert_eq!(
            module_path_to_rel_file("std.core", Some("std")).unwrap(),
            Path::new("core.plumb")
        );
        assert_eq!(
            module_path_to_rel_file("policy.grid_2", None).unwrap(),
            Path::new("policy").join("grid_2.plumb")
        );
        for invalid in [
            "", ".", "x..y", "x.y.", "x/y", r"x\y", "x.2y", "x-y", "import.x",
        ] {
            assert!(matches!(
                refusal(module_path_to_rel_file(invalid, None)),
                LoaderError::InvalidPath(_)
            ));
        }
        assert!(matches!(
            refusal(module_path_to_rel_file("std", Some("std"))),
            LoaderError::InvalidPath(_)
        ));
        let root = tempfile::tempdir().unwrap();
        write(root.path(), "a.b.plumb", b"");
        assert!(matches!(
            refusal(generate_lockfile(root.path())),
            LoaderError::InvalidPath(_)
        ));
    }

    #[test]
    fn loads_recursive_imports_with_stable_ids_and_retains_cycles() {
        let (std_root, mut lock) = library();
        write(std_root.path(), "a_unused.plumb", b"");
        lock.modules.insert(
            "std.a_unused".into(),
            generate_lockfile(std_root.path())
                .unwrap()
                .modules
                .remove("std.a_unused")
                .unwrap(),
        );
        // Dependency discovery follows source imports, including with absent lockfile metadata.
        lock.modules
            .get_mut("std.astronomy.ladder.parallax")
            .unwrap()
            .imports
            .clear();
        let lock_bytes = write_lock(std_root.path(), &lock);

        let workspace = tempfile::tempdir().unwrap();
        let entry = write(
            workspace.path(),
            "app/main.plumb",
            b"import z.branch\nimport std.astronomy.ladder.parallax\n",
        );
        write(workspace.path(), "a.plumb", b"import z.branch\n");
        write(
            workspace.path(),
            "z/branch.plumb",
            b"import a\nimport app.main\n",
        );
        let load = || load_program(&entry, Some(workspace.path()), Some(std_root.path())).unwrap();
        let program = load();

        assert_eq!(program.entry_file.id, FileId(0));
        assert_eq!(program.modules["app.main"], program.entry_file);
        assert_eq!(
            program
                .modules
                .iter()
                .map(|(name, file)| (name.as_str(), file.id))
                .collect::<Vec<_>>(),
            [
                ("a", FileId(1)),
                ("app.main", FileId(0)),
                ("std.astronomy.ladder.parallax", FileId(STD_FILE_ID + 1)),
                ("std.core", FileId(STD_FILE_ID + 2)),
                ("z.branch", FileId(2)),
            ]
        );
        assert_eq!(program.store.bytes(&sha256_hex(DATA)), Some(DATA));
        assert_eq!(program.std_lock_sha256, sha256_hex(&lock_bytes));
        assert_eq!(program.inputs_sha256, load().inputs_sha256);

        let report = crate::check::check_with_modules(
            std::slice::from_ref(&program.entry_file),
            &program.modules,
            &program.store,
        );
        let cycles: Vec<_> = report
            .diagnostics
            .iter()
            .filter(|d| d.code == crate::syntax::diag::Code::DependencyCycle)
            .collect();
        assert_eq!(cycles.len(), 1, "{:?}", report.diagnostics);
        assert!(
            cycles[0]
                .message
                .contains("module `a` -> module `z.branch`"),
            "{}",
            cycles[0].message
        );
        assert!(report.findings.is_empty() && report.ir_sha256.is_empty());

        write(workspace.path(), "a.plumb", b"import z.branch\r\n");
        assert_ne!(program.inputs_sha256, load().inputs_sha256);
    }

    #[test]
    fn locked_std_entry_keeps_its_entry_id_when_imported() {
        let root = tempfile::tempdir().unwrap();
        let entry = write(root.path(), "core.plumb", b"import std.extra\n");
        write(root.path(), "extra.plumb", b"import std.core\n");
        write_lock(root.path(), &generate_lockfile(root.path()).unwrap());
        let program = load_program(&entry, None, Some(root.path())).unwrap();
        assert_eq!(program.entry_file.id, FileId(0));
        assert_eq!(program.modules["std.core"], program.entry_file);
        assert_eq!(program.modules["std.extra"].id, FileId(STD_FILE_ID + 1));
    }

    #[test]
    fn inputs_hash_binds_sorted_artifact_paths_independently_of_lockfile_keys() {
        let (std_root, mut lock) = library();
        let other = b"other";
        write(std_root.path(), "data/other.bin", other);
        lock.artifacts.insert(
            "aaa".into(),
            LockedArtifact {
                path: "data/other.bin".into(),
                sha256: sha256_hex(other),
                byte_length: other.len() as u64,
            },
        );
        write_lock(std_root.path(), &lock);
        let workspace = tempfile::tempdir().unwrap();
        let entry_bytes = b"import std.core\n";
        let entry = write(workspace.path(), "main.plumb", entry_bytes);
        let load = || load_program(&entry, None, Some(std_root.path())).unwrap();
        let program = load();

        let manifest = format!(
            " {}\nstd.core {}\nartifact \"std::data/other.bin\" {}\nartifact \"std::data/raw.bin\" {}\n",
            sha256_hex(entry_bytes),
            sha256_hex(CORE),
            sha256_hex(other),
            sha256_hex(DATA)
        );
        assert_eq!(program.inputs_sha256, sha256_hex(manifest.as_bytes()));

        let other_pin = lock.artifacts.remove("aaa").unwrap();
        lock.artifacts.insert("zzz".into(), other_pin);
        write_lock(std_root.path(), &lock);
        let renamed = load();
        assert_eq!(program.inputs_sha256, renamed.inputs_sha256);
        assert_ne!(program.std_lock_sha256, renamed.std_lock_sha256);

        write(std_root.path(), "data/moved.bin", other);
        lock.artifacts.get_mut("zzz").unwrap().path = "data/moved.bin".into();
        write_lock(std_root.path(), &lock);
        assert_ne!(program.inputs_sha256, load().inputs_sha256);
    }

    #[test]
    fn on_disk_std_requires_a_lock_and_pinned_imports() {
        let std_root = tempfile::tempdir().unwrap();
        let workspace = tempfile::tempdir().unwrap();
        let entry = write(
            workspace.path(),
            "main.plumb",
            b"import std.core\nimport sibling\n",
        );
        write(std_root.path(), "core.plumb", CORE);
        write(workspace.path(), "sibling.plumb", b"");
        let missing_lock = std_root.path().canonicalize().unwrap().join("lock.json");
        assert!(matches!(
            refusal(load_program(&entry, None, Some(std_root.path()))),
            LoaderError::MissingStdLock(path) if path == missing_lock
        ));

        fs::remove_file(std_root.path().join("core.plumb")).unwrap();
        let lock = generate_lockfile(std_root.path()).unwrap();
        write_lock(std_root.path(), &lock);
        assert!(matches!(
            refusal(load_program(&entry, None, Some(std_root.path()))),
            LoaderError::UnknownStdImport { name, .. } if name == "std.core"
        ));
    }

    #[test]
    fn locked_workspace_checks_entry_and_import_pins_at_load_time() {
        let workspace = tempfile::tempdir().unwrap();
        let root = workspace.path();
        let entry = write(root, "main.plumb", b"import helper\n");
        let helper = write(root, "helper.plumb", b"-- helper\n");
        load_program(&entry, None, None).unwrap();
        assert!(matches!(
            refusal(load_program_with_lock_mode(&entry, None, None, true)),
            LoaderError::MissingWorkspaceLock(_)
        ));
        let mut lock = write_lockfile_atomic(root, WORKSPACE_LOCK, None).unwrap();
        load_program_with_lock_mode(&entry, None, None, true).unwrap();
        let entry_path = entry.canonicalize().unwrap();
        let helper_path = helper.canonicalize().unwrap();

        write(root, "helper.plumb", b"-- edited\n");
        assert!(matches!(
            refusal(load_program_with_lock_mode(&entry, None, None, true)),
            LoaderError::ModuleHashMismatch { path, .. } if path == helper_path
        ));
        write(root, "helper.plumb", b"-- helper\n");
        write(root, "main.plumb", b"-- changed\n");
        assert!(matches!(
            refusal(load_program_with_lock_mode(&entry, None, None, true)),
            LoaderError::ModuleHashMismatch { path, .. } if path == entry_path
        ));
        write(root, "main.plumb", b"import helper\n");

        lock.modules.get_mut("helper").unwrap().byte_length -= 1;
        write(root, WORKSPACE_LOCK, &serde_json::to_vec(&lock).unwrap());
        assert!(matches!(
            refusal(load_program_with_lock_mode(&entry, None, None, true)),
            LoaderError::ModuleHashMismatch { path, .. } if path == helper_path
        ));
        lock.modules.remove("helper");
        write(root, WORKSPACE_LOCK, &serde_json::to_vec(&lock).unwrap());
        assert!(matches!(
            refusal(load_program_with_lock_mode(&entry, None, None, true)),
            LoaderError::UnpinnedModule(path) if path == helper_path
        ));
    }

    #[test]
    fn locked_workspace_refuses_unpinned_entries_and_stale_pins_it_does_not_import() {
        let workspace = tempfile::tempdir().unwrap();
        let root = workspace.path();
        let entry = write(root, "main.plumb", b"-- main\n");
        let bystander = write(root, "sub/bystander.plumb", b"-- bystander\n");
        let bystander_path = bystander.canonicalize().unwrap();
        write_lockfile_atomic(root, WORKSPACE_LOCK, None).unwrap();
        let program = load_program_with_lock_mode(&entry, None, None, true).unwrap();
        assert!(!program.modules.contains_key("sub.bystander"));

        // A module added after locking cannot be checked until it is pinned.
        let scratch = write(root, "sub/scratch.plumb", b"-- scratch\n");
        let scratch_path = scratch.canonicalize().unwrap();
        assert!(matches!(
            refusal(load_program_with_lock_mode(&scratch, None, None, true)),
            LoaderError::UnpinnedModule(path) if path == scratch_path
        ));
        assert!(matches!(
            refusal(load_program_with_lock_mode(&entry, None, None, true)),
            LoaderError::UnpinnedModule(path) if path == scratch_path
        ));
        load_program(&entry, None, None).unwrap();
        load_program(&scratch, None, None).unwrap();
        write_lockfile_atomic(root, WORKSPACE_LOCK, None).unwrap();
        load_program_with_lock_mode(&scratch, None, None, true).unwrap();

        // A pinned module the entry never imports still has to match its pin.
        write(root, "sub/bystander.plumb", b"-- edited\n");
        assert!(matches!(
            refusal(check_lockfile_up_to_date(root, WORKSPACE_LOCK, None)),
            LoaderError::ModuleHashMismatch { .. }
        ));
        for target in [&entry, &scratch] {
            assert!(matches!(
                refusal(load_program_with_lock_mode(target, None, None, true)),
                LoaderError::ModuleHashMismatch { path, .. } if path == bystander_path
            ));
        }
        fs::remove_file(&bystander).unwrap();
        assert!(matches!(
            refusal(load_program_with_lock_mode(&entry, None, None, true)),
            LoaderError::Io { path, source }
                if path == bystander_path && source.kind() == io::ErrorKind::NotFound
        ));

        write_lockfile_atomic(root, WORKSPACE_LOCK, None).unwrap();
        load_program_with_lock_mode(&entry, None, None, true).unwrap();
    }

    #[test]
    fn locked_workspace_requires_materialized_artifacts_of_unimported_modules() {
        let workspace = tempfile::tempdir().unwrap();
        let root = workspace.path();
        let entry = write(root, "main.plumb", b"-- main\n");
        write(
            root,
            "bystander.plumb",
            br#"artifact t : CSV from "table.csv""#,
        );
        let path = write(root, "table.csv", b"flux\n1\n");
        let artifact_path = path.canonicalize().unwrap();
        write_lockfile_atomic(root, WORKSPACE_LOCK, None).unwrap();
        load_program_with_lock_mode(&entry, None, None, true).unwrap();

        fs::write(&path, b"flux\n2\n").unwrap();
        assert!(matches!(
            refusal(load_program_with_lock_mode(&entry, None, None, true)),
            LoaderError::ArtifactHashMismatch { path, .. } if path == artifact_path
        ));
        fs::write(&path, b"version https://git-lfs.github.com/spec/v1\n").unwrap();
        assert!(matches!(
            refusal(load_program_with_lock_mode(&entry, None, None, true)),
            LoaderError::InvalidDataArtifact { path, detail }
                if path == artifact_path && detail.contains("git lfs pull")
        ));
    }

    #[cfg(unix)]
    #[test]
    fn locked_workspace_rejects_an_entry_redirected_outside_its_root() {
        use std::os::unix::fs::symlink;

        let workspace = tempfile::tempdir().unwrap();
        let outside = tempfile::tempdir().unwrap();
        let root = workspace.path();
        let entry = write(root, "main.plumb", b"");
        let nested = write(root, "sub/nested.plumb", b"");
        let entry_path = entry.canonicalize().unwrap();
        let nested_path = nested.canonicalize().unwrap();
        write_lockfile_atomic(root, WORKSPACE_LOCK, None).unwrap();

        let replacement = write(outside.path(), "nested.plumb", b"-- unpinned\n");
        write_lockfile_atomic(outside.path(), WORKSPACE_LOCK, None).unwrap();
        fs::remove_file(&entry).unwrap();
        symlink(replacement, &entry).unwrap();
        fs::remove_file(&nested).unwrap();
        fs::remove_dir(root.join("sub")).unwrap();
        symlink(outside.path(), root.join("sub")).unwrap();

        for (target, expected) in [(entry, entry_path), (nested, nested_path)] {
            assert!(matches!(
                refusal(load_program_with_lock_mode(&target, None, None, true)),
                LoaderError::InvalidPath(path) if path == expected
            ));
        }
    }

    #[test]
    fn lock_validate_and_check_reject_invalid_typed_artifacts() {
        let workspace = tempfile::tempdir().unwrap();
        let root = workspace.path();
        let lockfile = root.join(WORKSPACE_LOCK);
        let table = std::str::from_utf8(TABLE).unwrap();

        for (relative, kind, payload, error) in [
            (
                "tbl.json",
                "Table",
                table.replace("\"id\":", "\"surprise\":true,\"id\":"),
                "unknown field `surprise`",
            ),
            (
                "tbl.json",
                "Table",
                table.replace("plumb.table/v1", "plumb.table/v99"),
                "schema_version `plumb.table/v99` is not `plumb.table/v1`",
            ),
            ("tbl.json", "Matrix", table.into(), "expected Matrix"),
            (
                "tbl.dat",
                "Table",
                table.replace("\"id\":", "\"id\":\"duplicate\",\"id\":"),
                "duplicate JSON key `id`",
            ),
            ("tbl.dat", "Table", "{".into(), "invalid JSON"),
            (
                "tbl.json",
                "Table",
                "version https://git-lfs.github.com/spec/v1\n".into(),
                "git lfs pull",
            ),
        ] {
            let axes = br#"{"schema_version":"plumb.axis_manifest/v1","id":"empty","items":[]}"#;
            write(root, "axes.json", axes);
            let valid = table.replace(
                r#""axis_manifest_sha256":"""#,
                &format!(r#""axis_manifest_sha256":"{}""#, sha256_hex(axes)),
            );
            let source = format!(
                "artifact ax : Axes from \"axes.json\"\nartifact t : Table from \"{relative}\" axes ax\n"
            );
            let entry = write(root, "main.plumb", source.as_bytes());
            let path = write(root, relative, valid.as_bytes());
            let artifact_path = path.canonicalize().unwrap();
            let mut lock = write_lockfile_atomic(root, WORKSPACE_LOCK, None).unwrap();
            crate::runner::validate_dir(root).unwrap();
            let original_lock_bytes = fs::read(&lockfile).unwrap();

            let changed_source = source.replace(": Table", &format!(": {kind}"));
            fs::write(&entry, &changed_source).unwrap();
            fs::write(&path, &payload).unwrap();
            let check_error = |result: LoaderError| match result {
                LoaderError::InvalidDataArtifact {
                    path: artifact,
                    detail,
                } => {
                    assert_eq!(artifact, artifact_path);
                    assert!(detail.contains(error), "{detail}");
                }
                other => panic!("expected invalid artifact JSON, got {other}"),
            };
            check_error(refusal(write_lockfile_atomic(root, WORKSPACE_LOCK, None)));
            assert_eq!(fs::read(&lockfile).unwrap(), original_lock_bytes);

            let pin = lock.modules.get_mut("main").unwrap();
            pin.sha256 = sha256_hex(changed_source.as_bytes());
            pin.byte_length = changed_source.len() as u64;
            let pin = lock.artifacts.get_mut(relative).unwrap();
            pin.sha256 = sha256_hex(payload.as_bytes());
            pin.byte_length = payload.len() as u64;
            write(root, WORKSPACE_LOCK, &serde_json::to_vec(&lock).unwrap());
            check_error(refusal(load_and_verify_lockfile(root, WORKSPACE_LOCK)));
            if error == "git lfs pull" {
                let error = crate::runner::run_check(&entry, None).unwrap_err();
                assert_eq!(error.exit_code(), 2);
                assert!(error.to_string().contains("P0404"));
            } else {
                check_error(refusal(load_program(&entry, None, None)));
            }
            match crate::runner::validate_dir(root).unwrap_err() {
                crate::runner::RunnerError::Loader(error) => check_error(error),
                other => panic!("expected a loader error, got {other}"),
            }
            write(root, WORKSPACE_LOCK, &original_lock_bytes);
        }
    }

    #[test]
    fn conflicting_artifact_kinds_are_rejected_across_modules() {
        let workspace = tempfile::tempdir().unwrap();
        let root = workspace.path();
        let artifact = write(root, "tbl.dat", TABLE).canonicalize().unwrap();
        let entry = write(
            root,
            "main.plumb",
            b"import sibling\nartifact first : Table from \"tbl.dat\"\n",
        );
        let sibling = write(
            root,
            "sibling.plumb",
            b"artifact second : Table from \"tbl.dat\"\n",
        );
        let mut lock = write_lockfile_atomic(root, WORKSPACE_LOCK, None).unwrap();
        assert_eq!(lock.artifacts.len(), 1);
        load_program(&entry, None, None).unwrap();

        let changed = b"artifact second : Matrix from \"tbl.dat\"\n";
        fs::write(sibling, changed).unwrap();
        let check_error = |error| {
            assert!(matches!(
                error,
                LoaderError::InvalidDataArtifact { path, detail }
                    if path == artifact && detail == "conflicting declared artifact kinds: Table and Matrix"
            ));
        };
        check_error(refusal(write_lockfile_atomic(root, WORKSPACE_LOCK, None)));

        let pin = lock.modules.get_mut("sibling").unwrap();
        pin.sha256 = sha256_hex(changed);
        pin.byte_length = changed.len() as u64;
        write(root, WORKSPACE_LOCK, &serde_json::to_vec(&lock).unwrap());
        check_error(refusal(load_and_verify_lockfile(root, WORKSPACE_LOCK)));
        check_error(refusal(load_program(&entry, None, None)));
    }

    #[test]
    fn deeply_nested_module_discovers_ancestor_lockfile_and_workspace_root() {
        let workspace = tempfile::tempdir().unwrap();
        write(workspace.path(), "common/helper.plumb", b"-- helper\n");
        write(workspace.path(), "data/obs.json", TABLE);
        let deep = write(
            workspace.path(),
            "a/b/c/deep.plumb",
            b"import common.helper\nartifact obs : Table from \"data/obs.json\"\n",
        );
        // Hidden and target directories must be ignored by `plumb lock`.
        write(workspace.path(), ".git/ignored.plumb", b"not valid plumb\n");
        write(
            workspace.path(),
            "target/ignored.plumb",
            b"not valid plumb\n",
        );

        let lock = write_lockfile_atomic(workspace.path(), "plumb.lock", None).unwrap();
        assert_eq!(lock.modules.len(), 2);
        assert!(lock.artifacts.contains_key("data/obs.json"));
        check_lockfile_up_to_date(workspace.path(), "plumb.lock", None).unwrap();

        let loaded = load_program(&deep, None, None).unwrap();
        assert!(loaded.modules.contains_key("common.helper"));
        assert_eq!(
            loaded.store.sha256_for_path("data/obs.json"),
            Some(sha256_hex(TABLE).as_str())
        );
    }

    #[test]
    fn relocking_preserves_unchanged_revisions_and_bumps_changed_ones() {
        let workspace = tempfile::tempdir().unwrap();
        write(workspace.path(), "stable.plumb", b"-- stable\n");
        write(workspace.path(), "evolving.plumb", b"-- first\n");

        let first = write_lockfile_atomic(workspace.path(), "plumb.lock", None).unwrap();
        assert_eq!(first.modules["stable"].revision, 1);
        assert_eq!(first.modules["stable"].supersedes, None);
        assert_eq!(first.modules["evolving"].revision, 1);
        assert_eq!(first.modules["evolving"].supersedes, None);

        write(workspace.path(), "evolving.plumb", b"-- second\n");
        assert!(matches!(
            refusal(check_lockfile_up_to_date(
                workspace.path(),
                "plumb.lock",
                None
            )),
            LoaderError::ModuleHashMismatch { .. }
        ));

        let second = write_lockfile_atomic(workspace.path(), "plumb.lock", None).unwrap();
        assert_eq!(second.modules["stable"].revision, 1);
        assert_eq!(second.modules["stable"].supersedes, None);
        assert_eq!(second.modules["evolving"].revision, 2);
        assert_eq!(second.modules["evolving"].supersedes, Some(1));

        // Re-locking without changes preserves both revisions cleanly.
        let third = write_lockfile_atomic(workspace.path(), "plumb.lock", None).unwrap();
        assert_eq!(third, second);
        check_lockfile_up_to_date(workspace.path(), "plumb.lock", None).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn refuses_symlinked_workspace_plumb_lock() {
        use std::os::unix::fs::symlink;

        let outside = tempfile::tempdir().unwrap();
        let workspace = tempfile::tempdir().unwrap();
        let entry = write(workspace.path(), "main.plumb", b"-- ok\n");
        let real_lock = write_lockfile_atomic(workspace.path(), "plumb.lock", None).unwrap();
        let outside_lock = outside.path().join("plumb.lock");
        fs::write(
            &outside_lock,
            serde_json::to_vec_pretty(&real_lock).unwrap(),
        )
        .unwrap();
        let ws_lock = workspace.path().join("plumb.lock");
        fs::remove_file(&ws_lock).unwrap();
        symlink(&outside_lock, &ws_lock).unwrap();

        assert!(matches!(
            refusal(load_program_with_lock_mode(&entry, None, None, true)),
            LoaderError::InvalidPath(_)
        ));
        load_program(&entry, None, None).unwrap();
    }
}
