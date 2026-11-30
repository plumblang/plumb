use crate::check::MemoryStore;
use crate::domain::json::{StrictJsonError, parse_json_strict};
use crate::evidence::sha256_hex;
use crate::syntax::ast::{ItemKind, Pin};
use crate::syntax::lexer::Kw;
use crate::syntax::parser::parse;
use crate::syntax::span::{FileId, SourceFile};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, Write};
use std::path::{MAIN_SEPARATOR, Path, PathBuf};
use thiserror::Error;

const LOCK_SCHEMA: &str = "plumb.lock/v1";
const STD_FILE_ID: u32 = 0x8000_0000;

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
    pub lockfile: Lockfile,
    pub lock_sha256: String,
    pub modules: BTreeMap<String, SourceFile>,
    pub store: MemoryStore,
}

#[derive(Debug, Clone)]
pub struct LoadedProgram {
    pub entry_file: SourceFile,
    /// An import of the entry file shares its FileId(0).
    pub modules: BTreeMap<String, SourceFile>,
    pub store: MemoryStore,
    /// SHA-256 of the empty byte string if no standard-library lockfile was loaded.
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
    #[error("module `{0}` is not pinned in the lockfile")]
    UnpinnedModule(PathBuf),
    #[error("more than one module pins `{0}`")]
    DuplicateModulePath(PathBuf),
    #[error("module `{module}` references unlocked artifact `{artifact}`")]
    UnpinnedArtifact { module: String, artifact: String },
    #[error("import `{0}` requires a standard-library root")]
    MissingStdRoot(String),
    #[error("too many modules for the reserved file ID ranges")]
    TooManyModules,
}

impl LoaderError {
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

pub fn load_and_verify_lockfile(
    root: &Path,
    lock_file_name: &str,
) -> Result<VerifiedLibrary, LoaderError> {
    let root = canonical_root(root)?;
    let lock_path = locked_file(&root, lock_file_name)?;
    let lock_bytes = io_at(&lock_path, fs::read(&lock_path))?;
    let lockfile: Lockfile = parse_json_strict(&lock_bytes, &lock_path.to_string_lossy())?;
    if lockfile.schema_version != LOCK_SCHEMA {
        return Err(LoaderError::SchemaVersion(lockfile.schema_version));
    }

    let mut modules = BTreeMap::new();
    let mut pinned_paths = BTreeSet::new();
    let mut ids = STD_FILE_ID..=u32::MAX;
    for (name, pin) in &lockfile.modules {
        module_path_to_rel_file(name, None)?;
        let path = locked_file(&root, &pin.path)?;
        if !is_plumb_file(&path) {
            return Err(LoaderError::InvalidPath(path));
        }
        if !pinned_paths.insert(path.clone()) {
            return Err(LoaderError::DuplicateModulePath(path));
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
        file.id = FileId(ids.next().ok_or(LoaderError::TooManyModules)?);
        for art_path in source_artifact_paths(&file) {
            if !lockfile.artifacts.contains_key(&art_path)
                && !lockfile.artifacts.values().any(|p| p.path == art_path)
            {
                return Err(LoaderError::UnpinnedArtifact {
                    module: name.clone(),
                    artifact: art_path,
                });
            }
        }
        modules.insert(name.clone(), file);
        for artifact in &pin.artifacts {
            if !lockfile.artifacts.contains_key(artifact) {
                return Err(LoaderError::UnpinnedArtifact {
                    module: name.clone(),
                    artifact: artifact.clone(),
                });
            }
        }
    }
    if let Some(path) = plumb_files(&root)?.difference(&pinned_paths).next() {
        return Err(LoaderError::UnpinnedModule(path.clone()));
    }

    let mut store = MemoryStore::default();
    for pin in lockfile.artifacts.values() {
        let path = locked_file(&root, &pin.path)?;
        let bytes = io_at(&path, fs::read(&path))?;
        if let Some(actual) = pin_mismatch(&bytes, &pin.sha256, pin.byte_length) {
            return Err(LoaderError::ArtifactHashMismatch {
                path,
                expected: pin_label(&pin.sha256, pin.byte_length),
                actual,
            });
        }
        store.insert_path(pin.path.clone(), pin.sha256.clone(), bytes);
    }

    Ok(VerifiedLibrary {
        lockfile,
        lock_sha256: sha256_hex(&lock_bytes),
        modules,
        store,
    })
}

/// Generates revision 1 module and `from "..."` artifact pins under the `std` prefix.
pub fn generate_lockfile(root: &Path) -> Result<Lockfile, LoaderError> {
    generate_lockfile_with_prefix(root, Some("std"))
}

pub fn generate_lockfile_with_prefix(
    root: &Path,
    module_prefix: Option<&str>,
) -> Result<Lockfile, LoaderError> {
    let root = canonical_root(root)?;
    let mut modules = BTreeMap::new();
    let mut artifacts = BTreeMap::new();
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
        if module_path_to_rel_file(&name, module_prefix)? != relative {
            return Err(LoaderError::InvalidPath(path));
        }
        let path = rooted_file(&root, relative)?;
        let bytes = io_at(&path, fs::read(&path))?;
        let sha256 = sha256_hex(&bytes);
        let byte_length = bytes.len() as u64;
        let source = source_file(&path, bytes)?;
        let mod_artifacts: Vec<String> = source_artifact_paths(&source).into_iter().collect();
        for art_rel in &mod_artifacts {
            if !artifacts.contains_key(art_rel) {
                let art_path = locked_file(&root, art_rel)?;
                let art_bytes = io_at(&art_path, fs::read(&art_path))?;
                let art_sha = sha256_hex(&art_bytes);
                let art_len = art_bytes.len() as u64;
                artifacts.insert(
                    art_rel.clone(),
                    LockedArtifact {
                        path: art_rel.clone(),
                        sha256: art_sha,
                        byte_length: art_len,
                    },
                );
            }
        }
        modules.insert(
            name,
            LockedModule {
                path: relative_text,
                sha256,
                byte_length,
                revision: 1,
                supersedes: None,
                imports: source_imports(&source).collect(),
                artifacts: mod_artifacts,
            },
        );
    }
    Ok(Lockfile {
        schema_version: LOCK_SCHEMA.into(),
        modules,
        artifacts,
    })
}

pub fn write_lockfile_atomic(
    root: &Path,
    lock_file_name: &str,
    module_prefix: Option<&str>,
) -> Result<Lockfile, LoaderError> {
    let lock = generate_lockfile_with_prefix(root, module_prefix)?;
    let root_canon = canonical_root(root)?;
    let final_path = root_canon.join(lock_file_name);
    let tmp_path = root_canon.join(format!(".{lock_file_name}.tmp"));
    let mut bytes = serde_json::to_vec_pretty(&lock).map_err(|source| {
        LoaderError::StrictJson(StrictJsonError::Syntax {
            path: final_path.display().to_string(),
            source,
        })
    })?;
    bytes.push(b'\n');
    {
        let mut f = io_at(&tmp_path, fs::File::create(&tmp_path))?;
        io_at(&tmp_path, f.write_all(&bytes))?;
        io_at(&tmp_path, f.sync_all())?;
    }
    io_at(&final_path, fs::rename(&tmp_path, &final_path))?;
    Ok(lock)
}

pub fn module_path_to_rel_file(
    dotted: &str,
    strip_prefix: Option<&str>,
) -> Result<PathBuf, LoaderError> {
    let invalid = || LoaderError::InvalidPath(PathBuf::from(dotted));
    if !dotted.split('.').all(valid_identifier) {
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
    let workspace_root = canonical_root(
        workspace_root
            .or_else(|| entry_path.parent())
            .unwrap_or_else(|| Path::new(".")),
    )?;
    let std_root = std_root.map(canonical_root).transpose()?;
    let mut library = match std_root.as_deref() {
        Some(root) => optional_std_lock(root)?,
        None => None,
    };

    let entry_absolute = io_at(entry_path, entry_path.canonicalize())?;
    let locked_entry = library
        .as_mut()
        .zip(std_root.as_deref())
        .and_then(|(library, root)| {
            let (name, _) = library
                .lockfile
                .modules
                .iter()
                .find(|(_, pin)| root.join(&pin.path) == entry_absolute)?;
            library.modules.get_mut(name)
        });
    let entry_file = match locked_entry {
        Some(source) => {
            source.id = FileId(0);
            source.name = entry_path.to_string_lossy().into_owned();
            source.clone()
        }
        None => {
            require_regular_file(&entry_absolute)?;
            let bytes = io_at(&entry_absolute, fs::read(&entry_absolute))?;
            source_file(entry_path, bytes)?
        }
    };
    let mut pending: BTreeSet<_> = source_imports(&entry_file).collect();
    if std_root.is_some()
        && let Some(ref lib) = library
        && lib.modules.contains_key("std.core")
    {
        pending.insert("std.core".to_string());
    }
    let mut modules = BTreeMap::new();
    while let Some(name) = pending.pop_first() {
        if modules.contains_key(&name) {
            continue;
        }
        let source = if is_std_module(&name) {
            let relative = module_path_to_rel_file(&name, Some("std"))?;
            let root = std_root
                .as_deref()
                .ok_or_else(|| LoaderError::MissingStdRoot(name.clone()))?;
            match &mut library {
                Some(library) => library
                    .modules
                    .remove(&name)
                    .ok_or_else(|| LoaderError::UnpinnedModule(root.join(relative)))?,
                None => read_import(root, &relative, &entry_absolute, &entry_file)?,
            }
        } else {
            let relative = module_path_to_rel_file(&name, None)?;
            read_import(&workspace_root, &relative, &entry_absolute, &entry_file)?
        };
        pending.extend(source_imports(&source));
        modules.insert(name, source);
    }

    let mut workspace_ids = 1..STD_FILE_ID;
    let mut std_ids = STD_FILE_ID..=u32::MAX;
    for (name, source) in &mut modules {
        if source == &entry_file {
            continue;
        }
        let id = if is_std_module(name) {
            std_ids.next()
        } else {
            workspace_ids.next()
        };
        source.id = FileId(id.ok_or(LoaderError::TooManyModules)?);
    }

    let mut artifact_hashes = BTreeSet::new();
    let (mut store, std_lock_sha256) = match library {
        Some(library) => {
            artifact_hashes.extend(
                library
                    .lockfile
                    .artifacts
                    .into_values()
                    .map(|pin| pin.sha256),
            );
            (library.store, library.lock_sha256)
        }
        None => (MemoryStore::default(), sha256_hex(b"")),
    };
    if let Some((lock_root, ws_lock)) = find_workspace_lock(&workspace_root, &entry_absolute)? {
        for pin in ws_lock.artifacts.values() {
            let path = locked_file(&lock_root, &pin.path)?;
            let bytes = io_at(&path, fs::read(&path))?;
            if let Some(actual) = pin_mismatch(&bytes, &pin.sha256, pin.byte_length) {
                return Err(LoaderError::ArtifactHashMismatch {
                    path,
                    expected: pin_label(&pin.sha256, pin.byte_length),
                    actual,
                });
            }
            artifact_hashes.insert(pin.sha256.clone());
            store.insert_path(pin.path.clone(), pin.sha256.clone(), bytes);
        }
    }
    let inputs_sha256 = hash_inputs(&entry_file, &modules, &artifact_hashes);
    Ok(LoadedProgram {
        entry_file,
        modules,
        store,
        std_lock_sha256,
        inputs_sha256,
    })
}

fn optional_std_lock(root: &Path) -> Result<Option<VerifiedLibrary>, LoaderError> {
    let path = root.join("lock.json");
    match path.symlink_metadata() {
        Ok(_) => load_and_verify_lockfile(root, "lock.json").map(Some),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(error) => Err(LoaderError::Io {
            path,
            source: error,
        }),
    }
}

fn is_std_module(name: &str) -> bool {
    name.starts_with("std.")
}

fn valid_identifier(segment: &str) -> bool {
    let mut bytes = segment.bytes();
    bytes
        .next()
        .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
        && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
        && Kw::from_word(segment).is_none()
}

fn find_workspace_lock(
    workspace_root: &Path,
    entry_absolute: &Path,
) -> Result<Option<(PathBuf, Lockfile)>, LoaderError> {
    let mut candidates = Vec::new();
    candidates.push(workspace_root.to_path_buf());
    if let Some(parent) = entry_absolute.parent() {
        if !candidates.iter().any(|p| p == parent) {
            candidates.push(parent.to_path_buf());
        }
        if let Some(grand) = parent.parent()
            && !candidates.iter().any(|p| p == grand)
        {
            candidates.push(grand.to_path_buf());
        }
    }
    for dir in candidates {
        let lock_path = dir.join("plumb.lock");
        match lock_path.symlink_metadata() {
            Ok(_) => {
                let bytes = io_at(&lock_path, fs::read(&lock_path))?;
                let lock: Lockfile = parse_json_strict(&bytes, &lock_path.to_string_lossy())?;
                if lock.schema_version != LOCK_SCHEMA {
                    return Err(LoaderError::SchemaVersion(lock.schema_version));
                }
                return Ok(Some((dir, lock)));
            }
            Err(error) if error.kind() == io::ErrorKind::NotFound => continue,
            Err(error) => {
                return Err(LoaderError::Io {
                    path: lock_path,
                    source: error,
                });
            }
        }
    }
    Ok(None)
}

fn source_imports(source: &SourceFile) -> impl Iterator<Item = String> {
    parse(source)
        .module
        .imports
        .into_iter()
        .map(|import| import.path.dotted())
}

fn source_artifact_paths(source: &SourceFile) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for item in parse(source).module.items {
        if let ItemKind::Artifact { pins, .. } = item.kind {
            for pin in pins {
                if let Pin::From(lit) = pin.node {
                    out.insert(lit.value);
                }
            }
        }
    }
    out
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
    artifact_hashes: &BTreeSet<String>,
) -> String {
    use std::fmt::Write as _;

    let mut manifest = String::new();
    // The empty module name identifies the entry. Artifact lines have no name separator.
    for (name, file) in std::iter::once(("", entry))
        .chain(modules.iter().map(|(name, source)| (name.as_str(), source)))
    {
        let sha256 = sha256_hex(file.text.as_bytes());
        writeln!(&mut manifest, "{name} {sha256}").expect("write to String");
    }
    for sha256 in artifact_hashes {
        writeln!(&mut manifest, "{sha256}").expect("write to String");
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

fn locked_file(root: &Path, relative: &str) -> Result<PathBuf, LoaderError> {
    if relative.contains(['\\', ':', '\0'])
        || relative
            .split('/')
            .any(|part| matches!(part, "" | "." | ".."))
    {
        return Err(LoaderError::InvalidPath(PathBuf::from(relative)));
    }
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

    fn write(root: &Path, relative: &str, bytes: &[u8]) -> PathBuf {
        let path = root.join(relative);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, bytes).unwrap();
        path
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
            "astronomy/parallax.plumb",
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
        let parallax = &lock.modules["std.astronomy.parallax"];
        assert_eq!(parallax.path, "astronomy/parallax.plumb");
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
        lock.schema_version = "plumb.lock/v2".into();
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
            module_path_to_rel_file("std.astronomy.parallax", Some("std")).unwrap(),
            Path::new("astronomy").join("parallax.plumb")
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
            "", ".", "x..y", "x.y.", "x/y", r"x\y", "x.2y", "x-y", "x.import",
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
            .get_mut("std.astronomy.parallax")
            .unwrap()
            .imports
            .clear();
        let lock_bytes = write_lock(std_root.path(), &lock);

        let workspace = tempfile::tempdir().unwrap();
        let entry = write(
            workspace.path(),
            "app/main.plumb",
            b"import z.branch\nimport std.astronomy.parallax\n",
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
                ("std.astronomy.parallax", FileId(STD_FILE_ID)),
                ("std.core", FileId(STD_FILE_ID + 1)),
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
        assert_eq!(program.modules["std.extra"].id, FileId(STD_FILE_ID));
    }

    #[test]
    fn inputs_hash_sorts_content_digests_independently_of_lockfile_keys() {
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

        let mut digests = [sha256_hex(DATA), sha256_hex(other)];
        digests.sort();
        let manifest = format!(
            " {}\nstd.core {}\n{}\n{}\n",
            sha256_hex(entry_bytes),
            sha256_hex(CORE),
            digests[0],
            digests[1]
        );
        assert_eq!(program.inputs_sha256, sha256_hex(manifest.as_bytes()));

        let other_pin = lock.artifacts.remove("aaa").unwrap();
        lock.artifacts.insert("zzz".into(), other_pin);
        write_lock(std_root.path(), &lock);
        let renamed = load();
        assert_eq!(program.inputs_sha256, renamed.inputs_sha256);
        assert_ne!(program.std_lock_sha256, renamed.std_lock_sha256);
    }

    #[test]
    fn unlocked_std_uses_direct_paths_while_locked_std_requires_a_pin() {
        let std_root = tempfile::tempdir().unwrap();
        let workspace = tempfile::tempdir().unwrap();
        let entry = write(
            workspace.path(),
            "main.plumb",
            b"import std.core\nimport sibling\n",
        );
        write(std_root.path(), "core.plumb", CORE);
        write(workspace.path(), "sibling.plumb", b"");
        let program = load_program(&entry, None, Some(std_root.path())).unwrap();
        assert_eq!(program.modules["sibling"].id, FileId(1));
        assert_eq!(program.modules["std.core"].id, FileId(STD_FILE_ID));
        assert_eq!(program.std_lock_sha256, sha256_hex(b""));
        assert!(matches!(
            refusal(load_program(&entry, None, None)),
            LoaderError::MissingStdRoot(name) if name == "std.core"
        ));

        fs::remove_file(std_root.path().join("core.plumb")).unwrap();
        let lock = generate_lockfile(std_root.path()).unwrap();
        write_lock(std_root.path(), &lock);
        assert!(matches!(
            refusal(load_program(&entry, None, Some(std_root.path()))),
            LoaderError::UnpinnedModule(path) if path.ends_with("core.plumb")
        ));
    }
}
