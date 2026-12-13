use super::RunnerError;
use crate::loader::StdFacts;
use plumb_check::Report;
use plumb_check::module_cache::{BaselineReplay, CHECKED_MODULE_SCHEMA, ModuleResults};
use plumb_domain::json::parse_json_strict;
use plumb_evaluate::linalg::{CertificateMemo, CertificateSession, SpdCertificate, SpdKey};
use plumb_syntax::diag::Severity;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet},
    fs,
    io::Write,
    path::{Path, PathBuf},
    sync::Arc,
};
use tempfile::NamedTempFile;

pub const BUILD_ID: &str = env!("PLUMB_BUILD_ID");

const MAGIC: &[u8; 8] = b"PLMBSPD1";
const SCOPE_PACK_SCHEMA: &str = "plumb.scope_pack/v1";
const AUDIT_CACHE_SCHEMA: &str = "plumb.audit_cache/v1";
const MAX_SCOPE_PACK_BYTES: u64 = 1024 * 1024;
const MAX_AUDIT_CACHE_BYTES: u64 = 64 * 1024 * 1024;
const MAX_CHECKED_MODULE_BYTES: u64 = 64 * 1024 * 1024;
const BASELINE_REPLAY_SCHEMA: &str = "plumb.baseline_replay/v1";
const MAX_BASELINE_REPLAY_BYTES: u64 = 64 * 1024 * 1024;
const STD_SEAL_SCHEMA: &str = "plumb.std_seal/v1";
const MAX_STD_SEAL_BYTES: u64 = 1024 * 1024;
const MANAGED_BUCKETS: [&str; 4] = ["certificates", "scope-packs", "audits", "modules"];
const LEAN_BUCKET: &str = "lean-cache";

#[doc(hidden)]
pub fn mac(key: &[u8; 32], id: &str, bytes: &[u8]) -> [u8; 32] {
    let mut inner = [0x36; 64];
    let mut outer = [0x5c; 64];
    for (i, b) in key.iter().enumerate() {
        inner[i] ^= b;
        outer[i] ^= b;
    }
    let mut h = Sha256::new();
    h.update(inner);
    h.update(id.as_bytes());
    h.update(bytes);
    let mut result = Sha256::new();
    result.update(outer);
    result.update(h.finalize());
    result.finalize().into()
}

fn mac_eq(expected: &[u8; 32], actual: &[u8]) -> bool {
    actual.len() == 32
        && expected
            .iter()
            .zip(actual)
            .fold(0u8, |acc, (a, b)| acc | (a ^ b))
            == 0
}

fn is_sha256_hex(text: &str) -> bool {
    text.len() == 64 && text.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

pub(crate) fn data_cache_root() -> Option<PathBuf> {
    cache_location(None).map(|(root, _)| root)
}

fn configured_cache_root() -> Option<(PathBuf, Option<PathBuf>)> {
    cache_location(std::env::var_os("PLUMB_RESULT_CACHE_DIR"))
}

fn cache_location(result_root: Option<std::ffi::OsString>) -> Option<(PathBuf, Option<PathBuf>)> {
    let home =
        std::env::var_os(if cfg!(windows) { "USERPROFILE" } else { "HOME" }).map(PathBuf::from);
    let root = result_root
        .or_else(|| std::env::var_os("PLUMB_CACHE_DIR"))
        .map(PathBuf::from)
        .or_else(|| {
            if cfg!(unix) {
                std::env::var_os("XDG_CACHE_HOME")
                    .map(PathBuf::from)
                    .or_else(|| home.as_ref().map(|p| p.join(".cache")))
                    .map(|p| p.join("plumb"))
            } else {
                std::env::var_os("LOCALAPPDATA").map(|p| PathBuf::from(p).join("plumb"))
            }
        })?;
    Some((root, home))
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[doc(hidden)]
pub struct BackendOutput {
    pub stdout: String,
    pub camb: Option<super::camb::Output>,
}

#[derive(Clone, Copy)]
#[doc(hidden)]
pub struct AuditCacheInput<'a> {
    pub std_lock_sha256: &'a str,
    pub inputs_sha256: &'a str,
    pub workspace_lock_sha256: Option<&'a str>,
    pub theory: &'a str,
    pub scope: &'a str,
    pub witness_sha256: Option<&'a str>,
    pub fix_sha256: Option<&'a str>,
    pub locked: bool,
    pub backend_tag: &'a str,
}

impl AuditCacheInput<'_> {
    fn pack_key(&self) -> Option<String> {
        let bytes = serde_json::to_vec(&(
            "plumb.scope_pack_key/v1",
            BUILD_ID,
            self.std_lock_sha256,
            self.inputs_sha256,
            self.workspace_lock_sha256,
            self.theory,
            self.scope,
            self.witness_sha256,
            self.fix_sha256,
            self.locked,
            self.backend_tag,
        ))
        .ok()?;
        Some(crate::evidence::sha256_hex(&bytes))
    }

    fn audit_key(&self, ir_sha256: &str) -> Option<String> {
        let bytes = serde_json::to_vec(&(
            "plumb.audit_cache_key/v1",
            BUILD_ID,
            self.std_lock_sha256,
            self.inputs_sha256,
            self.workspace_lock_sha256,
            ir_sha256,
            self.theory,
            self.scope,
            self.witness_sha256,
            self.fix_sha256,
            self.locked,
            self.backend_tag,
        ))
        .ok()?;
        Some(crate::evidence::sha256_hex(&bytes))
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[doc(hidden)]
pub struct ScopePack {
    pub schema_version: String,
    pub build_id: String,
    pub ir_sha256: String,
    pub has_lean_claims: bool,
    pub certificate_keys: BTreeSet<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct CachedAudit {
    schema_version: String,
    build_id: String,
    ir_sha256: String,
    report: Report,
    declared_limits: BTreeMap<String, String>,
}

/// The authenticated identity of a checked module, echoed in its body and re-checked on load.
#[derive(Debug, Clone, Copy)]
pub struct CheckedModuleId<'a> {
    pub key: &'a str,
    pub module: &'a str,
    pub source_sha256: &'a str,
    pub interface_sha256: &'a str,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[doc(hidden)]
pub struct CheckedModule {
    pub schema_version: String,
    pub build_id: String,
    pub key: String,
    pub module: String,
    pub source_sha256: String,
    pub interface_sha256: String,
    pub results: ModuleResults,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct StoredReplay {
    schema_version: String,
    build_id: String,
    key: String,
    context_sha256: String,
    replay: BaselineReplay,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CacheBucketStatus {
    pub name: String,
    pub exists: bool,
    pub entries: usize,
    pub bytes: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CacheStatus {
    pub cache_dir: String,
    pub build_id: String,
    pub exists: bool,
    pub total_entries: usize,
    pub total_bytes: u64,
    pub buckets: Vec<CacheBucketStatus>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CacheCleanReport {
    pub cache_dir: String,
    pub removed_entries: usize,
    pub removed_bytes: u64,
    pub buckets_cleaned: Vec<String>,
}

#[doc(hidden)]
pub struct DiskMemo {
    pub dir: PathBuf,
    pub key: [u8; 32],
    pub packs: PathBuf,
    pub audits: PathBuf,
    pub modules: PathBuf,
}

impl DiskMemo {
    #[cfg(unix)]
    pub(super) fn open(workspace: &Path, enabled: bool) -> Option<Self> {
        if !enabled {
            return None;
        }
        let (root, home) = configured_cache_root()?;
        Self::open_at(workspace, &root, home.as_deref())
    }

    #[cfg(not(unix))]
    pub(super) fn open(_: &Path, _: bool) -> Option<Self> {
        None
    }

    #[cfg(unix)]
    fn open_at(workspace: &Path, path: &Path, home: Option<&Path>) -> Option<Self> {
        use std::io::Read;
        use std::os::unix::fs::MetadataExt;
        let private = |p: &Path| super::lean::validate_cache_path(workspace, p, home, true).ok();
        let root = private(path)?;
        let dir = private(&root.join("certificates"))?;
        let packs = private(&root.join("scope-packs"))?;
        let audits = private(&root.join("audits"))?;
        let modules = private(&root.join("modules"))?;
        if [&dir, &packs, &audits, &modules]
            .iter()
            .any(|bucket| bucket.parent() != Some(&root))
        {
            return None;
        }
        let path = dir.join("key");
        if !path.exists() {
            let mut key = [0; 32];
            fs::File::open("/dev/urandom")
                .ok()?
                .read_exact(&mut key)
                .ok()?;
            let mut tmp = NamedTempFile::new_in(&dir).ok()?;
            tmp.write_all(&key).ok()?;
            tmp.as_file().sync_all().ok()?;
            if let Err(err) = tmp.persist_noclobber(&path)
                && err.error.kind() != std::io::ErrorKind::AlreadyExists
            {
                return None;
            }
        }
        let meta = path.symlink_metadata().ok()?;
        if !meta.is_file()
            || meta.mode() & 0o777 != 0o600
            || meta.uid() != dir.metadata().ok()?.uid()
            || meta.len() != 32
        {
            return None;
        }
        Some(Self {
            dir,
            key: fs::read(path).ok()?.try_into().ok()?,
            packs,
            audits,
            modules,
        })
    }

    fn read_authenticated(
        &self,
        dir: &Path,
        file: &str,
        mac_id: &str,
        max_bytes: u64,
    ) -> Option<Vec<u8>> {
        let path = dir.join(file);
        let meta = path.symlink_metadata().ok()?;
        if !meta.is_file() || meta.len() > max_bytes {
            return None;
        }
        let bytes = fs::read(path).ok()?;
        let (tag, body) = bytes.split_at_checked(32)?;
        if !mac_eq(&mac(&self.key, mac_id, body), tag) {
            return None;
        }
        Some(body.to_vec())
    }

    fn write_authenticated(&self, dir: &Path, file: &str, mac_id: &str, body: &[u8]) -> Option<()> {
        let mut bytes = Vec::with_capacity(32 + body.len());
        bytes.extend_from_slice(&mac(&self.key, mac_id, body));
        bytes.extend_from_slice(body);
        atomic(dir, file, &bytes)
    }

    #[doc(hidden)]
    pub fn backend_output(&self, digest: &str) -> Option<BackendOutput> {
        let id = format!("backend-{digest}");
        // Bound the JSON encoding of 1 MiB of spectra and two 64 KiB text files.
        let body = self.read_authenticated(&self.dir, &id, &id, 8 * 1024 * 1024)?;
        serde_json::from_slice(&body).ok()
    }

    #[doc(hidden)]
    pub fn save_backend(&self, digest: &str, output: &BackendOutput) {
        let Ok(body) = serde_json::to_vec(output) else {
            return;
        };
        let id = format!("backend-{digest}");
        self.write_authenticated(&self.dir, &id, &id, &body);
    }

    fn save(&self, id: &str, cert: &SpdCertificate) -> Option<()> {
        let mut body = Vec::new();
        body.extend(MAGIC);
        body.extend((cert.scales().len() as u64).to_le_bytes());
        for scale in cert.scales() {
            body.extend((((scale.to_bits() >> 52) as i16) - 1023).to_le_bytes());
        }
        body.extend(cert.sigma().to_le_bytes());
        body.extend(cert.floor().to_le_bytes());
        for &v in cert.packed() {
            body.extend(v.to_le_bytes());
        }
        body.extend(mac(&self.key, id, &body));
        atomic(&self.dir, id, &body)
    }

    #[doc(hidden)]
    pub fn scope_pack(&self, input: &AuditCacheInput<'_>) -> Option<ScopePack> {
        let key = input.pack_key()?;
        let mac_id = format!("pack-{key}");
        let body = self.read_authenticated(&self.packs, &key, &mac_id, MAX_SCOPE_PACK_BYTES)?;
        let pack: ScopePack = parse_json_strict(&body, "scope pack").ok()?;
        if pack.schema_version != SCOPE_PACK_SCHEMA
            || pack.build_id != BUILD_ID
            || !is_sha256_hex(&pack.ir_sha256)
            || !pack.certificate_keys.iter().all(|k| is_sha256_hex(k))
        {
            return None;
        }
        Some(pack)
    }

    #[doc(hidden)]
    pub fn save_scope_pack(
        &self,
        input: &AuditCacheInput<'_>,
        ir_sha256: &str,
        has_lean_claims: bool,
        certificate_keys: &BTreeSet<String>,
    ) -> Option<()> {
        if !is_sha256_hex(ir_sha256) {
            return None;
        }
        let key = input.pack_key()?;
        let pack = ScopePack {
            schema_version: SCOPE_PACK_SCHEMA.to_owned(),
            build_id: BUILD_ID.to_owned(),
            ir_sha256: ir_sha256.to_owned(),
            has_lean_claims,
            certificate_keys: certificate_keys.clone(),
        };
        let body = serde_json::to_vec(&pack).ok()?;
        let mac_id = format!("pack-{key}");
        self.write_authenticated(&self.packs, &key, &mac_id, &body)
    }

    #[doc(hidden)]
    pub fn audit_report(
        &self,
        input: &AuditCacheInput<'_>,
        expected_ir: &str,
    ) -> Option<(Report, BTreeMap<String, String>)> {
        if !is_sha256_hex(expected_ir) {
            return None;
        }
        let key = input.audit_key(expected_ir)?;
        let mac_id = format!("audit-{key}");
        let body = self.read_authenticated(&self.audits, &key, &mac_id, MAX_AUDIT_CACHE_BYTES)?;
        let cached: CachedAudit = parse_json_strict(&body, "audit cache").ok()?;
        if cached.schema_version != AUDIT_CACHE_SCHEMA
            || cached.build_id != BUILD_ID
            || cached.ir_sha256 != expected_ir
            || cached.report.ir_sha256 != expected_ir
            || cached
                .report
                .diagnostics
                .iter()
                .any(|d| d.severity == Severity::Error)
        {
            return None;
        }
        Some((cached.report, cached.declared_limits))
    }

    #[doc(hidden)]
    pub fn save_audit_report(
        &self,
        input: &AuditCacheInput<'_>,
        report: &Report,
        limits: &BTreeMap<String, String>,
    ) -> Option<()> {
        if !is_sha256_hex(&report.ir_sha256)
            || report
                .diagnostics
                .iter()
                .any(|d| d.severity == Severity::Error)
        {
            return None;
        }
        let key = input.audit_key(&report.ir_sha256)?;
        let entry = CachedAudit {
            schema_version: AUDIT_CACHE_SCHEMA.to_owned(),
            build_id: BUILD_ID.to_owned(),
            ir_sha256: report.ir_sha256.clone(),
            report: report.clone(),
            declared_limits: limits.clone(),
        };
        let body = serde_json::to_vec(&entry).ok()?;
        if body.len() as u64 > MAX_AUDIT_CACHE_BYTES {
            return None;
        }
        let mac_id = format!("audit-{key}");
        self.write_authenticated(&self.audits, &key, &mac_id, &body)
    }

    /// Returns the stored results only when the tag authenticates the exact body and the body
    /// names this build, key, module and source.
    #[doc(hidden)]
    pub fn checked_module(&self, id: &CheckedModuleId<'_>) -> Option<ModuleResults> {
        if !is_sha256_hex(id.key) {
            return None;
        }
        let mac_id = format!("module-{}", id.key);
        let body =
            self.read_authenticated(&self.modules, id.key, &mac_id, MAX_CHECKED_MODULE_BYTES)?;
        let checked: CheckedModule = parse_json_strict(&body, "checked module").ok()?;
        (checked.schema_version == CHECKED_MODULE_SCHEMA
            && checked.build_id == BUILD_ID
            && checked.key == id.key
            && checked.module == id.module
            && checked.source_sha256 == id.source_sha256
            && checked.interface_sha256 == id.interface_sha256)
            .then_some(checked.results)
    }

    #[doc(hidden)]
    pub fn save_checked_module(
        &self,
        id: &CheckedModuleId<'_>,
        results: &ModuleResults,
    ) -> Option<()> {
        if !is_sha256_hex(id.key) {
            return None;
        }
        let checked = CheckedModule {
            schema_version: CHECKED_MODULE_SCHEMA.to_owned(),
            build_id: BUILD_ID.to_owned(),
            key: id.key.to_owned(),
            module: id.module.to_owned(),
            source_sha256: id.source_sha256.to_owned(),
            interface_sha256: id.interface_sha256.to_owned(),
            results: results.clone(),
        };
        let body = serde_json::to_vec(&checked).ok()?;
        if body.len() as u64 > MAX_CHECKED_MODULE_BYTES {
            return None;
        }
        let mac_id = format!("module-{}", id.key);
        self.write_authenticated(&self.modules, id.key, &mac_id, &body)
    }

    /// Returns the stored replay only when the tag authenticates the exact body and the body
    /// names this build, key and replay context.
    #[doc(hidden)]
    pub fn baseline_replay(&self, key: &str, context_sha256: &str) -> Option<BaselineReplay> {
        if !is_sha256_hex(key) {
            return None;
        }
        let mac_id = format!("replay-{key}");
        let body =
            self.read_authenticated(&self.modules, key, &mac_id, MAX_BASELINE_REPLAY_BYTES)?;
        let stored: StoredReplay = parse_json_strict(&body, "baseline replay").ok()?;
        (stored.schema_version == BASELINE_REPLAY_SCHEMA
            && stored.build_id == BUILD_ID
            && stored.key == key
            && stored.context_sha256 == context_sha256)
            .then_some(stored.replay)
    }

    #[doc(hidden)]
    pub fn save_baseline_replay(
        &self,
        key: &str,
        context_sha256: &str,
        replay: &BaselineReplay,
    ) -> Option<()> {
        if !is_sha256_hex(key) {
            return None;
        }
        let stored = StoredReplay {
            schema_version: BASELINE_REPLAY_SCHEMA.to_owned(),
            build_id: BUILD_ID.to_owned(),
            key: key.to_owned(),
            context_sha256: context_sha256.to_owned(),
            replay: replay.clone(),
        };
        let body = serde_json::to_vec(&stored).ok()?;
        if body.len() as u64 > MAX_BASELINE_REPLAY_BYTES {
            return None;
        }
        self.write_authenticated(&self.modules, key, &format!("replay-{key}"), &body)
    }

    fn std_seal_name() -> String {
        crate::evidence::sha256_hex(
            &serde_json::to_vec(&(STD_SEAL_SCHEMA, BUILD_ID)).expect("seal id serializes"),
        )
    }

    /// What an authenticated seal records about this build's embedded std lock, verified in full.
    #[doc(hidden)]
    pub fn std_seal(&self, std_lock_sha256: &str) -> Option<StdFacts> {
        let name = Self::std_seal_name();
        let mac_id = format!("std-seal-{name}");
        let body = self.read_authenticated(&self.modules, &name, &mac_id, MAX_STD_SEAL_BYTES)?;
        let seal: StdSeal = parse_json_strict(&body, "std seal").ok()?;
        (seal.schema_version == STD_SEAL_SCHEMA
            && seal.build_id == BUILD_ID
            && seal.std_lock_sha256 == std_lock_sha256)
            .then_some(seal.facts)
    }

    #[doc(hidden)]
    pub fn save_std_seal(&self, std_lock_sha256: &str, facts: &StdFacts) -> Option<()> {
        let name = Self::std_seal_name();
        let body = serde_json::to_vec(&StdSeal {
            schema_version: STD_SEAL_SCHEMA.to_owned(),
            build_id: BUILD_ID.to_owned(),
            std_lock_sha256: std_lock_sha256.to_owned(),
            facts: facts.clone(),
        })
        .ok()?;
        self.write_authenticated(&self.modules, &name, &format!("std-seal-{name}"), &body)
    }
}

/// Records that this build's embedded standard library passed full verification.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct StdSeal {
    schema_version: String,
    build_id: String,
    std_lock_sha256: String,
    facts: StdFacts,
}

fn atomic(dir: &Path, name: &str, bytes: &[u8]) -> Option<()> {
    let mut tmp = NamedTempFile::new_in(dir).ok()?;
    tmp.write_all(bytes).ok()?;
    tmp.as_file().sync_all().ok()?;
    tmp.persist(dir.join(name)).ok()?;
    Some(())
}

impl CertificateMemo for DiskMemo {
    fn spd(&self, key: &SpdKey) -> Option<Arc<SpdCertificate>> {
        let id = key.digest(BUILD_ID);
        let n = *key.matrix.shape.first()?;
        let packed = n.checked_mul(n.checked_add(1)?)? / 2;
        let length = 64usize
            .checked_add(n.checked_mul(2)?)?
            .checked_add(packed.checked_mul(8)?)?;
        let path = self.dir.join(&id);
        let meta = path.symlink_metadata().ok()?;
        if !meta.is_file() || meta.len() != length as u64 {
            return None;
        }
        let bytes = fs::read(path).ok()?;
        if bytes.len() != length {
            return None;
        }
        let (body, tag) = bytes.split_at(length - 32);
        if !mac_eq(&mac(&self.key, &id, body), tag) {
            return None;
        }
        let body = body.strip_prefix(MAGIC)?;
        if u64::from_le_bytes(body[..8].try_into().ok()?) != n as u64 {
            return None;
        }
        let scales = body[8..8 + n * 2]
            .as_chunks::<2>()
            .0
            .iter()
            .map(|b| i16::from_le_bytes([b[0], b[1]]))
            .collect::<Vec<_>>();
        let mut numbers = body[8 + n * 2..]
            .as_chunks::<8>()
            .0
            .iter()
            .map(|b| f64::from_le_bytes(*b));
        let cert = SpdCertificate::restore(
            key.matrix,
            &scales,
            numbers.next()?,
            numbers.next()?,
            numbers.collect(),
        )?;
        Some(Arc::new(cert))
    }
}

pub type CertificateMemory = RefCell<BTreeMap<String, Arc<SpdCertificate>>>;

/// Dense-covariance certificates kept in memory by a long-lived process, over the private cache.
pub(super) struct WarmMemo<'a> {
    pub disk: Option<&'a DiskMemo>,
    pub memory: Option<&'a CertificateMemory>,
}

impl CertificateMemo for WarmMemo<'_> {
    fn spd(&self, key: &SpdKey) -> Option<Arc<SpdCertificate>> {
        let id = key.digest(BUILD_ID);
        if let Some(cert) = self.memory.and_then(|m| m.borrow().get(&id).cloned()) {
            return Some(cert);
        }
        let cert = self.disk?.spd(key)?;
        if let Some(memory) = self.memory {
            memory.borrow_mut().insert(id, Arc::clone(&cert));
        }
        Some(cert)
    }
}

impl<'a> WarmMemo<'a> {
    /// Certificates of the private cache alone, for a run without a long-lived process.
    pub(super) fn disk(disk: Option<&'a DiskMemo>) -> Self {
        Self { disk, memory: None }
    }

    pub(super) fn session(&self) -> CertificateSession<'_> {
        if self.disk.is_none() && self.memory.is_none() {
            return CertificateSession::default();
        }
        CertificateSession::new(self, BUILD_ID)
    }

    pub(super) fn persist(&self, session: &CertificateSession) -> (Vec<String>, BTreeSet<String>) {
        let hits = session.take_hits();
        let mut keys = hits.clone();
        for (id, cert) in session.take_fresh() {
            if let Some(memory) = self.memory {
                memory.borrow_mut().insert(id.clone(), Arc::clone(&cert));
            }
            if self
                .disk
                .is_some_and(|disk| disk.save(&id, &cert).is_some())
            {
                keys.insert(id);
            }
        }
        (hits.into_iter().collect(), keys)
    }
}

#[cfg(unix)]
fn validated_cache_root(cwd: &Path) -> Result<PathBuf, RunnerError> {
    let (root, home) = configured_cache_root().ok_or_else(|| {
        RunnerError::Validation(
            "no private cache directory configured (set HOME, XDG_CACHE_HOME, or PLUMB_CACHE_DIR)"
                .into(),
        )
    })?;
    super::lean::validate_cache_path(cwd, &root, home.as_deref(), false)
        .map_err(RunnerError::Validation)
}

#[cfg(not(unix))]
fn validated_cache_root(_cwd: &Path) -> Result<PathBuf, RunnerError> {
    let (root, _) = configured_cache_root().ok_or_else(|| {
        RunnerError::Validation(
            "no private cache directory configured (set PLUMB_CACHE_DIR or LOCALAPPDATA)".into(),
        )
    })?;
    if !root.is_absolute() {
        return Err(RunnerError::Validation(format!(
            "cache path `{}` must be absolute",
            root.display()
        )));
    }
    Ok(root)
}

fn dir_stats_no_symlinks(dir: &Path) -> Result<(usize, u64), RunnerError> {
    let mut entries = 0usize;
    let mut bytes = 0u64;
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        let meta = path.symlink_metadata()?;
        if meta.file_type().is_symlink() {
            continue;
        }
        if meta.is_dir() {
            let (sub_entries, sub_bytes) = dir_stats_no_symlinks(&path)?;
            entries += sub_entries;
            bytes += sub_bytes;
        } else if meta.is_file() {
            entries += 1;
            bytes += meta.len();
        }
    }
    Ok((entries, bytes))
}

fn remove_dir_no_symlinks(dir: &Path) -> Result<(usize, u64), RunnerError> {
    let mut removed_entries = 0usize;
    let mut removed_bytes = 0u64;
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        let meta = path.symlink_metadata()?;
        if meta.file_type().is_symlink() {
            fs::remove_file(&path)?;
            removed_entries += 1;
        } else if meta.is_dir() {
            let (sub_entries, sub_bytes) = remove_dir_no_symlinks(&path)?;
            removed_entries += sub_entries;
            removed_bytes += sub_bytes;
        } else {
            removed_bytes += meta.len();
            fs::remove_file(&path)?;
            removed_entries += 1;
        }
    }
    fs::remove_dir(dir)?;
    Ok((removed_entries, removed_bytes))
}

pub fn cache_status(cwd: &Path) -> Result<CacheStatus, RunnerError> {
    let root = validated_cache_root(cwd)?;
    let exists = root.exists();
    let mut buckets = Vec::new();
    let mut total_entries = 0usize;
    let mut total_bytes = 0u64;
    for name in MANAGED_BUCKETS.into_iter().chain([LEAN_BUCKET]) {
        let path = root.join(name);
        match path.symlink_metadata() {
            Ok(meta) if meta.is_dir() && !meta.file_type().is_symlink() => {
                let (entries, bytes) = dir_stats_no_symlinks(&path)?;
                total_entries += entries;
                total_bytes += bytes;
                buckets.push(CacheBucketStatus {
                    name: name.to_owned(),
                    exists: true,
                    entries,
                    bytes,
                });
            }
            Ok(_) => {
                return Err(RunnerError::Validation(format!(
                    "cache bucket `{}` is not a regular directory",
                    path.display()
                )));
            }
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
                buckets.push(CacheBucketStatus {
                    name: name.to_owned(),
                    exists: false,
                    entries: 0,
                    bytes: 0,
                });
            }
            Err(err) => return Err(err.into()),
        }
    }
    Ok(CacheStatus {
        cache_dir: root.display().to_string(),
        build_id: BUILD_ID.to_owned(),
        exists,
        total_entries,
        total_bytes,
        buckets,
    })
}

pub fn cache_clean(cwd: &Path, include_lean: bool) -> Result<CacheCleanReport, RunnerError> {
    let root = validated_cache_root(cwd)?;
    let cache_dir = root.display().to_string();
    if !root.exists() {
        return Ok(CacheCleanReport {
            cache_dir,
            removed_entries: 0,
            removed_bytes: 0,
            buckets_cleaned: Vec::new(),
        });
    }
    let mut targets: Vec<&str> = MANAGED_BUCKETS.to_vec();
    if include_lean {
        targets.push(LEAN_BUCKET);
    }
    let mut removed_entries = 0usize;
    let mut removed_bytes = 0u64;
    let mut buckets_cleaned = Vec::new();
    for name in targets {
        let path = root.join(name);
        match path.symlink_metadata() {
            Ok(meta) if meta.is_dir() && !meta.file_type().is_symlink() => {
                if path.canonicalize()?.parent() != Some(root.as_path()) {
                    return Err(RunnerError::Validation(format!(
                        "cache bucket `{}` resolves outside `{}`",
                        path.display(),
                        root.display()
                    )));
                }
                let (entries, bytes) = remove_dir_no_symlinks(&path)?;
                removed_entries += entries;
                removed_bytes += bytes;
                buckets_cleaned.push(name.to_owned());
            }
            Ok(_) => {
                return Err(RunnerError::Validation(format!(
                    "refusing to remove non-directory cache bucket `{}`",
                    path.display()
                )));
            }
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => {}
            Err(err) => return Err(err.into()),
        }
    }
    Ok(CacheCleanReport {
        cache_dir,
        removed_entries,
        removed_bytes,
        buckets_cleaned,
    })
}
