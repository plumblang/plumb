//! Content-addressed standard-library data cache and HTTPS/mirror resolver.
//!
//! The embedded `std/lock.json` is the sole integrity anchor. Every artifact read from disk cache,
//! a local checkout, a `file://` mirror, or an `https://` mirror is verified against both its
//! pinned `byte_length` and its pinned SHA-256 digest.

use super::{
    LoaderError, LockedArtifact, Lockfile, embedded_std, pin_label, verify_embedded_std_lock,
};
use crate::evidence::sha256_hex;
use crate::runner::memo::configured_cache_root;
use plumb_stdlib::{EMBEDDED_STD_LOCK, is_std_module};
use plumb_syntax::ast::ItemKind;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};
use std::time::Duration;
use tempfile::NamedTempFile;

pub const DEFAULT_DATA_MIRROR: &str = "https://data.plumb-lang.sh";
pub const DATA_BUCKET_DIR: &str = "sha256";
const MAX_REDIRECTS: u32 = 5;
const FETCH_CONCURRENCY: usize = 8;
const CONNECT_TIMEOUT: Duration = Duration::from_secs(15);
const READ_TIMEOUT: Duration = Duration::from_secs(60);
const GLOBAL_TIMEOUT: Duration = Duration::from_secs(180);

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DataMirror {
    Https(String),
    File(PathBuf),
}

impl DataMirror {
    pub fn parse(raw: &str) -> Result<Self, LoaderError> {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            return Err(LoaderError::DataMirror {
                mirror: raw.to_owned(),
                detail: "empty mirror entry".into(),
            });
        }
        if let Some(rest) = trimmed.strip_prefix("https://") {
            if rest.is_empty() || rest.starts_with('/') {
                return Err(LoaderError::DataMirror {
                    mirror: trimmed.to_owned(),
                    detail: "https:// mirror must include a host".into(),
                });
            }
            return Ok(Self::Https(trimmed.trim_end_matches('/').to_owned()));
        }
        if trimmed.starts_with("http://") {
            return Err(LoaderError::DataMirror {
                mirror: trimmed.to_owned(),
                detail: "plaintext http:// mirrors are refused; use https:// or file://".into(),
            });
        }
        if let Some(rest) = trimmed.strip_prefix("file://") {
            let path = parse_file_mirror_path(rest, trimmed)?;
            return Ok(Self::File(path));
        }
        Err(LoaderError::DataMirror {
            mirror: trimmed.to_owned(),
            detail: "mirror must start with https:// or file://".into(),
        })
    }

    pub fn display(&self) -> String {
        match self {
            Self::Https(url) => url.clone(),
            Self::File(path) => format!("file://{}", path.display()),
        }
    }
}

fn parse_file_mirror_path(rest: &str, original: &str) -> Result<PathBuf, LoaderError> {
    let stripped = rest.strip_prefix("localhost").unwrap_or(rest);
    if stripped.is_empty() {
        return Err(LoaderError::DataMirror {
            mirror: original.to_owned(),
            detail: "file:// mirror must name a directory".into(),
        });
    }
    #[cfg(windows)]
    let normalized = {
        let s = stripped
            .strip_prefix('/')
            .filter(|p| p.as_bytes().get(1) == Some(&b':'))
            .unwrap_or(stripped);
        s.replace('/', "\\")
    };
    #[cfg(not(windows))]
    let normalized = {
        if !stripped.starts_with('/') {
            return Err(LoaderError::DataMirror {
                mirror: original.to_owned(),
                detail: "file:// mirror path must be absolute (file:///...)".into(),
            });
        }
        stripped.to_owned()
    };
    Ok(PathBuf::from(normalized))
}

#[derive(Debug, Clone)]
pub struct DataConfig {
    pub offline: bool,
    /// Replay rehashes local blobs and never populates a cache.
    pub(crate) replay: bool,
    pub cache_root: Option<PathBuf>,
    pub mirrors: Vec<DataMirror>,
    pub local_std_dir: Option<PathBuf>,
    pub emit_notice: bool,
}

impl DataConfig {
    // A third-party import cannot authorize a download, even through a std dependency.
    pub(crate) fn for_modules<'a>(
        offline: bool,
        mut names: impl Iterator<Item = &'a str>,
    ) -> Result<Self, LoaderError> {
        Self::from_env(offline || names.any(super::library::is_vendor))
    }

    pub fn from_env(offline_flag: bool) -> Result<Self, LoaderError> {
        let offline = offline_flag || env_flag("PLUMB_OFFLINE");
        let cache_root = configured_cache_root().map(|(root, _)| root);
        let mirrors = match std::env::var("PLUMB_DATA_MIRROR") {
            Ok(val) if !val.trim().is_empty() => val
                .split(',')
                .filter(|part| !part.trim().is_empty())
                .map(DataMirror::parse)
                .collect::<Result<Vec<_>, _>>()?,
            _ => vec![DataMirror::Https(DEFAULT_DATA_MIRROR.to_owned())],
        };
        let local_std_dir = discover_local_std_dir();
        Ok(Self {
            offline,
            replay: false,
            cache_root,
            mirrors,
            local_std_dir,
            emit_notice: true,
        })
    }

    pub fn data_dir(&self) -> Option<PathBuf> {
        self.cache_root
            .as_ref()
            .map(|root| root.join(DATA_BUCKET_DIR))
    }
}

pub fn env_flag(name: &str) -> bool {
    std::env::var(name).is_ok_and(|value| {
        matches!(
            value.trim().to_ascii_lowercase().as_str(),
            "1" | "true" | "yes" | "on"
        )
    })
}

fn discover_local_std_dir() -> Option<PathBuf> {
    if env_flag("PLUMB_DATA_NO_LOCAL") {
        return None;
    }
    if let Some(explicit) = std::env::var_os("PLUMB_STD_DATA_DIR") {
        let path = PathBuf::from(explicit);
        if path.is_dir() {
            return Some(path);
        }
    }
    if let Ok(cwd) = std::env::current_dir() {
        let candidate = cwd.join("std");
        if candidate.join("lock.json").is_file() {
            return Some(candidate);
        }
    }
    // Dev and test binaries live under `<repo>/target/<profile>[/deps]/`; resolve on-disk `std/`
    // offline while still verifying every file's exact byte length and SHA-256 against the lock.
    if let Ok(exe) = std::env::current_exe() {
        for ancestor in exe.ancestors().skip(1).take(4) {
            let candidate = ancestor.join("std");
            if candidate.join("lock.json").is_file() {
                return Some(candidate);
            }
        }
    }
    None
}

fn is_sha256_hex(text: &str) -> bool {
    text.len() == 64 && text.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn read_verified_file(path: &Path, expected_sha: &str, expected_len: u64) -> Option<Arc<[u8]>> {
    let meta = fs::symlink_metadata(path).ok()?;
    if !meta.file_type().is_file() || meta.len() != expected_len {
        return None;
    }
    let bytes = fs::read(path).ok()?;
    if bytes.len() as u64 != expected_len || sha256_hex(&bytes) != expected_sha {
        return None;
    }
    Some(Arc::from(bytes))
}

fn ensure_data_dir(root: &Path) -> io::Result<PathBuf> {
    if let Ok(meta) = fs::symlink_metadata(root)
        && meta.file_type().is_symlink()
    {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("cache directory `{}` must not be a symlink", root.display()),
        ));
    }
    fs::create_dir_all(root)?;
    let dir = root.join(DATA_BUCKET_DIR);
    if let Ok(meta) = fs::symlink_metadata(&dir)
        && meta.file_type().is_symlink()
    {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!(
                "data cache directory `{}` must not be a symlink",
                dir.display()
            ),
        ));
    }
    fs::create_dir_all(&dir)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let _ = fs::set_permissions(&dir, fs::Permissions::from_mode(0o700));
    }
    Ok(dir)
}

fn persist_verified_blob(data_dir: &Path, sha256: &str, bytes: &[u8]) -> io::Result<()> {
    let target = data_dir.join(sha256);
    if read_verified_file(&target, sha256, bytes.len() as u64).is_some() {
        return Ok(());
    }
    let mut tmp = NamedTempFile::new_in(data_dir)?;
    tmp.write_all(bytes)?;
    tmp.as_file().sync_all()?;
    tmp.persist(&target).map_err(|e| e.error)?;
    Ok(())
}

fn http_agent() -> &'static ureq::Agent {
    static AGENT: OnceLock<ureq::Agent> = OnceLock::new();
    AGENT.get_or_init(|| {
        // Use ring (pure-Rust/asm, no cmake/nasm) so all 7 release targets cross-compile cleanly.
        #[allow(deprecated)]
        let _ = rustls::crypto::ring::default_provider().install_default();
        let tls = ureq::tls::TlsConfig::builder()
            .provider(ureq::tls::TlsProvider::Rustls)
            .root_certs(ureq::tls::RootCerts::WebPki)
            .build();
        let mut builder = ureq::Agent::config_builder()
            .https_only(true)
            .max_redirects(MAX_REDIRECTS)
            .max_redirects_will_error(true)
            .user_agent(format!("plumb/{}", env!("CARGO_PKG_VERSION")))
            .tls_config(tls)
            .timeout_connect(Some(CONNECT_TIMEOUT))
            .timeout_recv_body(Some(READ_TIMEOUT))
            .timeout_global(Some(GLOBAL_TIMEOUT));
        if let Some(proxy) = ureq::Proxy::try_from_env() {
            builder = builder.proxy(Some(proxy));
        }
        builder.build().new_agent()
    })
}

enum FetchError {
    Integrity { expected: String, actual: String },
    Transport(String),
}

fn download_from_https(
    base: &str,
    pin: &LockedArtifact,
    data_dir: Option<&Path>,
) -> Result<Arc<[u8]>, FetchError> {
    let url = format!("{base}/{DATA_BUCKET_DIR}/{}", pin.sha256);
    let response = http_agent()
        .get(&url)
        .call()
        .map_err(|err| FetchError::Transport(format!("{url}: {err}")))?;
    let mut reader = response.into_body().into_reader();
    let expected_len = pin.byte_length;
    let mut hasher = Sha256::new();
    let mut total: u64 = 0;
    let mut buf = [0u8; 64 * 1024];

    // Stream into a temp file in the cache directory when writable so oversized responses abort
    // before touching final cache paths and without unbounded memory growth.
    let mut tmp = data_dir.and_then(|dir| NamedTempFile::new_in(dir).ok());
    let mut memory = if tmp.is_none() {
        Vec::with_capacity(usize::try_from(expected_len).unwrap_or(0).min(1 << 20))
    } else {
        Vec::new()
    };

    loop {
        let n = reader
            .read(&mut buf)
            .map_err(|err| FetchError::Transport(format!("{url}: {err}")))?;
        if n == 0 {
            break;
        }
        let chunk = &buf[..n];
        total = total.saturating_add(n as u64);
        if total > expected_len {
            return Err(FetchError::Integrity {
                expected: pin_label(&pin.sha256, expected_len),
                actual: format!("response exceeded {expected_len} bytes from {url}"),
            });
        }
        hasher.update(chunk);
        if let Some(file) = tmp.as_mut() {
            file.write_all(chunk)
                .map_err(|err| FetchError::Transport(format!("cache write failed: {err}")))?;
        } else {
            memory.extend_from_slice(chunk);
        }
    }

    let actual_sha: String = hasher
        .finalize()
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    if total != expected_len || actual_sha != pin.sha256 {
        return Err(FetchError::Integrity {
            expected: pin_label(&pin.sha256, expected_len),
            actual: pin_label(&actual_sha, total),
        });
    }

    if let (Some(dir), Some(file)) = (data_dir, tmp) {
        let _ = file.as_file().sync_all();
        let target = dir.join(&pin.sha256);
        let bytes = fs::read(file.path()).map_err(|err| {
            FetchError::Transport(format!("failed to read staged download: {err}"))
        })?;
        // Atomic rename keeps concurrent `plumb` processes safe.
        let _ = file.persist(&target);
        Ok(Arc::from(bytes))
    } else {
        Ok(Arc::from(memory))
    }
}

fn fetch_pin_https(
    pin: &LockedArtifact,
    mirrors: &[DataMirror],
    data_dir: Option<&Path>,
) -> Result<Arc<[u8]>, LoaderError> {
    let mut last_error = String::new();
    for mirror in mirrors {
        let DataMirror::Https(base) = mirror else {
            continue;
        };
        match download_from_https(base, pin, data_dir) {
            Ok(bytes) => return Ok(bytes),
            // Integrity mismatch is a hard error with no fallback.
            Err(FetchError::Integrity { expected, actual }) => {
                return Err(LoaderError::DataIntegrity {
                    path: pin.path.clone(),
                    expected,
                    actual,
                });
            }
            Err(FetchError::Transport(detail)) => {
                last_error = detail;
            }
        }
    }
    Err(LoaderError::DataFetch {
        path: pin.path.clone(),
        sha256: pin.sha256.clone(),
        detail: if last_error.is_empty() {
            "no https:// mirror configured in PLUMB_DATA_MIRROR".into()
        } else {
            last_error
        },
    })
}

pub(crate) struct ResolvedBatch {
    pub blobs: BTreeMap<String, Arc<[u8]>>,
    pub already_cached: usize,
    pub fetched: usize,
    pub fetched_bytes: u64,
}

/// Resolves a set of pinned std artifacts from local cache, local checkout, `file://` mirrors,
/// or (when online) `https://` mirrors.
pub(crate) fn resolve_pins(
    pins: &[LockedArtifact],
    config: &DataConfig,
    suggested_fetch: &str,
) -> Result<ResolvedBatch, LoaderError> {
    let mut unique: BTreeMap<String, LockedArtifact> = BTreeMap::new();
    for pin in pins {
        if !is_sha256_hex(&pin.sha256) {
            return Err(LoaderError::EmbeddedStdLock(pin.path.clone()));
        }
        unique
            .entry(pin.sha256.clone())
            .or_insert_with(|| pin.clone());
    }

    let existing_data_dir = config
        .cache_root
        .as_deref()
        .map(|root| root.join(DATA_BUCKET_DIR));

    let mut blobs = BTreeMap::new();
    let mut missing = Vec::new();
    let mut already_cached = 0usize;

    for (sha, pin) in unique {
        // 1. Content-addressed disk cache (<cache>/sha256/<hex>) — read-only check; never create dir on hit/local fallback.
        if let Some(dir) = existing_data_dir.as_deref()
            && let Some(bytes) = read_verified_file(&dir.join(&sha), &sha, pin.byte_length)
        {
            blobs.insert(sha, bytes);
            already_cached += 1;
            continue;
        }
        // 2. Local repo checkout (`std/<pin.path>`) for dev and `cargo test`
        if let Some(std_dir) = config.local_std_dir.as_deref()
            && let Some(bytes) = read_verified_file(&std_dir.join(&pin.path), &sha, pin.byte_length)
        {
            blobs.insert(sha, bytes);
            already_cached += 1;
            continue;
        }
        // 3. `file://` mirrors (allowed offline too; hash mismatch is a hard error)
        let mut from_file_mirror = None;
        for mirror in &config.mirrors {
            if let DataMirror::File(base) = mirror {
                let candidate = base.join(DATA_BUCKET_DIR).join(&sha);
                match fs::symlink_metadata(&candidate) {
                    Ok(meta) if meta.file_type().is_file() => {
                        let bytes = super::io_at(&candidate, fs::read(&candidate))?;
                        let actual_len = bytes.len() as u64;
                        let actual_sha = sha256_hex(&bytes);
                        if actual_len != pin.byte_length || actual_sha != sha {
                            return Err(LoaderError::DataIntegrity {
                                path: pin.path.clone(),
                                expected: pin_label(&sha, pin.byte_length),
                                actual: pin_label(&actual_sha, actual_len),
                            });
                        }
                        if !config.replay
                            && let Some(root) = config.cache_root.as_deref()
                            && let Ok(dir) = ensure_data_dir(root)
                        {
                            let _ = persist_verified_blob(&dir, &sha, &bytes);
                        }
                        from_file_mirror = Some(Arc::from(bytes));
                        break;
                    }
                    Ok(_) => {
                        return Err(LoaderError::InvalidPath(candidate));
                    }
                    Err(err) if err.kind() == io::ErrorKind::NotFound => {}
                    Err(err) => {
                        return Err(LoaderError::Io {
                            path: candidate,
                            source: err,
                        });
                    }
                }
            }
        }
        if let Some(bytes) = from_file_mirror {
            blobs.insert(sha, bytes);
            already_cached += 1;
            continue;
        }
        missing.push(pin);
    }

    if missing.is_empty() {
        return Ok(ResolvedBatch {
            blobs,
            already_cached,
            fetched: 0,
            fetched_bytes: 0,
        });
    }

    if config.offline || config.replay {
        let entries = missing
            .iter()
            .map(|pin| {
                format!(
                    "{} (sha256 {}, {} bytes)",
                    pin.path, pin.sha256, pin.byte_length
                )
            })
            .collect();
        return Err(LoaderError::OfflineMissingData {
            missing: entries,
            fetch_command: suggested_fetch.to_owned(),
        });
    }

    // Only create `<cache_root>/sha256` once we are actually fetching over HTTPS.
    let data_dir = config
        .cache_root
        .as_deref()
        .and_then(|root| ensure_data_dir(root).ok());

    let workers = std::thread::available_parallelism()
        .map_or(1, usize::from)
        .min(FETCH_CONCURRENCY)
        .min(missing.len())
        .max(1);

    type FetchedBlobs = Result<Vec<(String, Arc<[u8]>)>, LoaderError>;
    let fetched_results: FetchedBlobs = if workers == 1 {
        missing
            .iter()
            .map(|pin| {
                let bytes = fetch_pin_https(pin, &config.mirrors, data_dir.as_deref())?;
                Ok((pin.sha256.clone(), bytes))
            })
            .collect()
    } else {
        let next = std::sync::atomic::AtomicUsize::new(0);
        let mirrors = &config.mirrors;
        let dir_ref = data_dir.as_deref();
        let missing_ref = &missing;
        std::thread::scope(|scope| {
            let handles: Vec<_> = (0..workers)
                .map(|_| {
                    let next = &next;
                    scope.spawn(move || -> FetchedBlobs {
                        let mut out = Vec::new();
                        loop {
                            let idx = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                            let Some(pin) = missing_ref.get(idx) else {
                                break;
                            };
                            let bytes = fetch_pin_https(pin, mirrors, dir_ref)?;
                            out.push((pin.sha256.clone(), bytes));
                        }
                        Ok(out)
                    })
                })
                .collect();
            let mut combined = Vec::with_capacity(missing.len());
            for handle in handles {
                combined.extend(handle.join().expect("std data fetch worker panicked")?);
            }
            Ok(combined)
        })
    };

    let fetched_pairs = fetched_results?;
    let fetched = fetched_pairs.len();
    let fetched_bytes: u64 = fetched_pairs.iter().map(|(_, b)| b.len() as u64).sum();
    for (sha, bytes) in fetched_pairs {
        blobs.insert(sha, bytes);
    }

    if config.emit_notice && fetched > 0 {
        let dest = data_dir
            .as_deref()
            .map(|d| format!(" into {}", d.display()))
            .unwrap_or_default();
        let noun = if fetched == 1 { "file" } else { "files" };
        eprintln!(
            "plumb: fetched {fetched} std data {noun} ({}){dest}",
            format_bytes(fetched_bytes)
        );
    }

    Ok(ResolvedBatch {
        blobs,
        already_cached,
        fetched,
        fetched_bytes,
    })
}

pub fn format_bytes(bytes: u64) -> String {
    const KIB: f64 = 1024.0;
    const MIB: f64 = 1024.0 * 1024.0;
    const GIB: f64 = 1024.0 * 1024.0 * 1024.0;
    let value = bytes as f64;
    if value >= GIB {
        format!("{:.2} GiB", value / GIB)
    } else if value >= MIB {
        format!("{:.2} MiB", value / MIB)
    } else if value >= KIB {
        format!("{:.1} KiB", value / KIB)
    } else {
        format!("{bytes} B")
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DataPathReport {
    pub cache_dir: String,
    pub data_dir: String,
    pub exists: bool,
    pub mirrors: Vec<String>,
    pub offline: bool,
    pub cached_entries: usize,
    pub cached_bytes: u64,
    pub total_std_artifacts: usize,
    pub total_std_bytes: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DataFetchReport {
    pub data_dir: String,
    pub requested: usize,
    pub already_cached: usize,
    pub fetched: usize,
    pub fetched_bytes: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DataCleanReport {
    pub data_dir: String,
    pub removed_entries: usize,
    pub removed_bytes: u64,
}

fn require_cache_root(config: &DataConfig) -> Result<PathBuf, LoaderError> {
    config.cache_root.clone().ok_or_else(|| {
        LoaderError::DataMirror {
            mirror: "PLUMB_CACHE_DIR".into(),
            detail: "no cache directory configured (set HOME, XDG_CACHE_HOME, LOCALAPPDATA, or PLUMB_CACHE_DIR)".into(),
        }
    })
}

fn embedded_lock() -> Result<Lockfile, LoaderError> {
    let lock = verify_embedded_std_lock()?;
    let _ = EMBEDDED_STD_LOCK;
    Ok(lock)
}

pub fn data_path(offline: bool) -> Result<DataPathReport, LoaderError> {
    let config = DataConfig::from_env(offline)?;
    let root = require_cache_root(&config)?;
    let data_dir = root.join(DATA_BUCKET_DIR);
    let lock = embedded_lock()?;
    let unique_std: BTreeMap<&str, u64> = lock
        .artifacts
        .values()
        .map(|pin| (pin.sha256.as_str(), pin.byte_length))
        .collect();
    let total_std_artifacts = unique_std.len();
    let total_std_bytes: u64 = unique_std.values().sum();

    let (exists, cached_entries, cached_bytes) = match fs::symlink_metadata(&data_dir) {
        Ok(meta) if meta.is_dir() && !meta.file_type().is_symlink() => {
            let mut entries = 0usize;
            let mut bytes = 0u64;
            for entry in super::io_at(&data_dir, fs::read_dir(&data_dir))? {
                let entry = super::io_at(&data_dir, entry)?;
                let path = entry.path();
                let meta = super::io_at(&path, fs::symlink_metadata(&path))?;
                if meta.file_type().is_file() {
                    entries += 1;
                    bytes += meta.len();
                }
            }
            (true, entries, bytes)
        }
        Ok(_) => {
            return Err(LoaderError::InvalidPath(data_dir));
        }
        Err(err) if err.kind() == io::ErrorKind::NotFound => (false, 0, 0),
        Err(err) => {
            return Err(LoaderError::Io {
                path: data_dir,
                source: err,
            });
        }
    };

    Ok(DataPathReport {
        cache_dir: root.display().to_string(),
        data_dir: data_dir.display().to_string(),
        exists,
        mirrors: config.mirrors.iter().map(DataMirror::display).collect(),
        offline: config.offline,
        cached_entries,
        cached_bytes,
        total_std_artifacts,
        total_std_bytes,
    })
}

pub fn data_fetch(
    all: bool,
    targets: &[String],
    offline: bool,
    emit_notice: bool,
) -> Result<DataFetchReport, LoaderError> {
    let mut config = DataConfig::from_env(offline)?;
    config.emit_notice = emit_notice;
    let root = require_cache_root(&config)?;
    let data_dir = super::io_at(&root, ensure_data_dir(&root))?;
    let lock = embedded_lock()?;

    let selected_pins: Vec<LockedArtifact> = if all {
        lock.artifacts.values().cloned().collect()
    } else {
        let modules = expand_std_targets(&lock, targets)?;
        let mut artifact_keys = BTreeSet::new();
        for module in &modules {
            if let Some(pin) = lock.modules.get(module) {
                artifact_keys.extend(pin.artifacts.iter().cloned());
            }
        }
        artifact_keys
            .into_iter()
            .filter_map(|key| lock.artifacts.get(&key).cloned())
            .collect()
    };

    // For explicit `plumb data fetch`, always persist into the data cache directory even when
    // resolved from a local checkout so `PLUMB_CACHE_DIR=/mnt/usb plumb data fetch --all` builds
    // a complete air-gap mirror.
    let mut unique: BTreeMap<String, LockedArtifact> = BTreeMap::new();
    for pin in &selected_pins {
        unique
            .entry(pin.sha256.clone())
            .or_insert_with(|| pin.clone());
    }
    let requested = unique.len();

    let suggested = if all {
        "plumb data fetch --all".to_owned()
    } else {
        format!("plumb data fetch {}", targets.join(" "))
    };
    let mut fetch_config = config.clone();
    // Skip local checkout only when populating cache? No — copy verified bytes into cache dir!
    let mut persisted_from_local = 0usize;
    let mut remaining = Vec::new();
    for (sha, pin) in unique {
        if read_verified_file(&data_dir.join(&sha), &sha, pin.byte_length).is_some() {
            persisted_from_local += 1;
            continue;
        }
        if let Some(std_dir) = config.local_std_dir.as_deref()
            && let Some(bytes) = read_verified_file(&std_dir.join(&pin.path), &sha, pin.byte_length)
        {
            super::io_at(&data_dir, persist_verified_blob(&data_dir, &sha, &bytes))?;
            persisted_from_local += 1;
            continue;
        }
        remaining.push(pin);
    }
    fetch_config.local_std_dir = None;
    let batch = resolve_pins(&remaining, &fetch_config, &suggested)?;

    Ok(DataFetchReport {
        data_dir: data_dir.display().to_string(),
        requested,
        already_cached: persisted_from_local + batch.already_cached,
        fetched: batch.fetched,
        fetched_bytes: batch.fetched_bytes,
    })
}

fn expand_std_targets(
    lock: &Lockfile,
    targets: &[String],
) -> Result<BTreeSet<String>, LoaderError> {
    let embedded = embedded_std()?;
    let mut parses = embedded.parses.clone();
    let mut scope_owners: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (name, source) in &embedded.modules {
        let parsed = parses.get(source);
        for item in &parsed.module.items {
            if let ItemKind::Scope {
                name: scope_name, ..
            } = &item.kind
            {
                scope_owners
                    .entry(scope_name.dotted())
                    .or_default()
                    .push(name.clone());
            }
        }
    }

    let mut pending = BTreeSet::new();
    for target in targets {
        if lock.modules.contains_key(target) {
            pending.insert(target.clone());
        } else if let Some(owners) = scope_owners.get(target) {
            pending.extend(owners.iter().cloned());
        } else {
            let candidates = lock
                .modules
                .keys()
                .map(String::as_str)
                .chain(scope_owners.keys().map(String::as_str));
            return Err(LoaderError::UnknownStdImport {
                help: format!(
                    "{}\nhelp: run `plumb list modules` or `plumb list scopes` to see available targets.",
                    super::suggestion(target, candidates)
                ),
                name: target.clone(),
            });
        }
    }

    let mut reached = BTreeSet::new();
    while let Some(name) = pending.pop_first() {
        if !reached.insert(name.clone()) {
            continue;
        }
        if let Some(pin) = lock.modules.get(&name) {
            for imp in &pin.imports {
                if is_std_module(imp) {
                    pending.insert(imp.clone());
                }
            }
        }
    }
    Ok(reached)
}

pub fn data_clean() -> Result<DataCleanReport, LoaderError> {
    let config = DataConfig::from_env(true)?;
    let root = require_cache_root(&config)?;
    let data_dir = root.join(DATA_BUCKET_DIR);
    let report_dir = data_dir.display().to_string();
    match fs::symlink_metadata(&data_dir) {
        Ok(meta) if meta.is_dir() && !meta.file_type().is_symlink() => {
            let mut removed_entries = 0usize;
            let mut removed_bytes = 0u64;
            for entry in super::io_at(&data_dir, fs::read_dir(&data_dir))? {
                let entry = super::io_at(&data_dir, entry)?;
                let path = entry.path();
                let meta = super::io_at(&path, fs::symlink_metadata(&path))?;
                if meta.file_type().is_symlink() {
                    super::io_at(&path, fs::remove_file(&path))?;
                    removed_entries += 1;
                } else if meta.is_file() {
                    removed_bytes += meta.len();
                    super::io_at(&path, fs::remove_file(&path))?;
                    removed_entries += 1;
                }
            }
            let _ = fs::remove_dir(&data_dir);
            Ok(DataCleanReport {
                data_dir: report_dir,
                removed_entries,
                removed_bytes,
            })
        }
        Ok(_) => Err(LoaderError::InvalidPath(data_dir)),
        Err(err) if err.kind() == io::ErrorKind::NotFound => Ok(DataCleanReport {
            data_dir: report_dir,
            removed_entries: 0,
            removed_bytes: 0,
        }),
        Err(err) => Err(LoaderError::Io {
            path: data_dir,
            source: err,
        }),
    }
}
