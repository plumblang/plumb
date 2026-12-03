use crate::evaluate::linalg::{CertificateMemo, CertificateSession, SpdCertificate, SpdKey};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeSet,
    fs,
    io::{Read, Write},
    path::{Path, PathBuf},
    sync::{Arc, OnceLock},
};
use tempfile::NamedTempFile;

const VERSION: &str = env!("CARGO_PKG_VERSION");
const MAGIC: &[u8; 8] = b"PLMBSPD1";

fn build_version() -> &'static str {
    static ID: OnceLock<String> = OnceLock::new();
    ID.get_or_init(|| {
        let mut hash = Sha256::new();
        hash.update(VERSION.as_bytes());
        for source in [
            include_bytes!("../evaluate/linalg/mod.rs").as_slice(),
            include_bytes!("../evaluate/linalg/dense.rs").as_slice(),
            include_bytes!("../evaluate/linalg/small.rs").as_slice(),
            include_bytes!("../evaluate/linalg/session.rs").as_slice(),
            include_bytes!("../evaluate/linalg/validated.rs").as_slice(),
            include_bytes!("memo.rs").as_slice(),
        ] {
            hash.update((source.len() as u64).to_le_bytes());
            hash.update(source);
        }
        format!("{VERSION}:{:x}", hash.finalize())
    })
}

fn mac(key: &[u8; 32], id: &str, bytes: &[u8]) -> [u8; 32] {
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

#[derive(serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct BackendOutput {
    pub stdout: String,
    pub camb: Option<super::camb::Output>,
}

pub(super) struct DiskMemo {
    dir: PathBuf,
    key: [u8; 32],
    packs: PathBuf,
}
impl DiskMemo {
    #[cfg(unix)]
    pub(super) fn open(workspace: &Path, enabled: bool) -> Option<Self> {
        if !enabled {
            return None;
        }
        let home = std::env::var_os("HOME").map(PathBuf::from);
        let root = std::env::var_os("PLUMB_CACHE_DIR")
            .map(PathBuf::from)
            .or_else(|| {
                std::env::var_os("XDG_CACHE_HOME")
                    .map(PathBuf::from)
                    .or_else(|| home.as_ref().map(|p| p.join(".cache")))
                    .map(|p| p.join("plumb"))
            })?;
        Self::open_at(workspace, &root, home.as_deref())
    }
    #[cfg(not(unix))]
    pub(super) fn open(_: &Path, _: bool) -> Option<Self> {
        None
    }
    #[cfg(unix)]
    fn open_at(workspace: &Path, path: &Path, home: Option<&Path>) -> Option<Self> {
        use std::os::unix::fs::MetadataExt;
        let private = |p: &Path| super::lean::validate_cache_path(workspace, p, home, true).ok();
        let root = private(path)?;
        let dir = private(&root.join("certificates"))?;
        let packs = private(&root.join("scope-packs"))?;
        if dir.parent() != Some(&root) || packs.parent() != Some(&root) {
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
        })
    }

    pub(super) fn backend_output(&self, digest: &str) -> Option<BackendOutput> {
        let id = format!("backend-{digest}");
        let path = self.dir.join(&id);
        let meta = path.symlink_metadata().ok()?;
        // Bound the JSON encoding of 1 MiB of spectra and two 64 KiB text files.
        if !meta.is_file() || meta.len() > 8 * 1024 * 1024 {
            return None;
        }
        let bytes = fs::read(path).ok()?;
        let (tag, body) = bytes.split_at_checked(32)?;
        if tag != mac(&self.key, &id, body) {
            return None;
        }
        serde_json::from_slice(body).ok()
    }

    pub(super) fn save_backend(&self, digest: &str, output: &BackendOutput) {
        let Ok(body) = serde_json::to_vec(output) else {
            return;
        };
        let id = format!("backend-{digest}");
        let mut bytes = mac(&self.key, &id, &body).to_vec();
        bytes.extend_from_slice(&body);
        atomic(&self.dir, &id, &bytes);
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
    // TODO(performance): read back persisted scope-packs to avoid per-process std reload and
    // elaboration overhead (deferred until core language and kernels stabilize).
    pub(super) fn record_pack(
        &self,
        lock: &str,
        inputs: &str,
        ir: &str,
        keys: &BTreeSet<String>,
    ) -> Option<()> {
        let parts = serde_json::to_vec(&(build_version(), lock, inputs, ir)).ok()?;
        atomic(
            &self.packs,
            &crate::evidence::sha256_hex(&parts),
            &serde_json::to_vec(keys).ok()?,
        )
    }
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
        let id = key.digest(build_version());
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
        if mac(&self.key, &id, body)
            .iter()
            .zip(tag)
            .fold(0, |v, (a, b)| v | (a ^ b))
            != 0
        {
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

pub(super) fn session(disk: Option<&DiskMemo>) -> CertificateSession<'_> {
    disk.map(|d| CertificateSession::new(d, build_version()))
        .unwrap_or_default()
}
pub(super) fn persist(
    disk: Option<&DiskMemo>,
    session: &CertificateSession,
) -> (Vec<String>, BTreeSet<String>) {
    let hits = session.take_hits();
    let mut keys = hits.clone();
    if let Some(disk) = disk {
        for (id, cert) in session.take_fresh() {
            if disk.save(&id, &cert).is_some() {
                keys.insert(id);
            }
        }
    }
    (hits.into_iter().collect(), keys)
}

#[cfg(test)]
mod tests {
    #[test]
    fn cached_backend_output_is_bound_to_the_request_and_resists_corruption() {
        let tmp = tempfile::tempdir().unwrap();
        let cache = super::DiskMemo {
            dir: tmp.path().to_owned(),
            key: [17; 32],
            packs: tmp.path().to_owned(),
        };
        let (a, b) = ("a".repeat(64), "b".repeat(64));
        cache.save_backend(
            &a,
            &super::BackendOutput {
                stdout: "solver output".to_owned(),
                camb: None,
            },
        );
        assert_eq!(cache.backend_output(&a).unwrap().stdout, "solver output");
        let file = tmp.path().join(format!("backend-{a}"));
        std::fs::copy(&file, tmp.path().join(format!("backend-{b}"))).unwrap();
        assert!(cache.backend_output(&b).is_none());
        let mut bytes = std::fs::read(&file).unwrap();
        *bytes.last_mut().unwrap() ^= 1;
        std::fs::write(&file, bytes).unwrap();
        assert!(cache.backend_output(&a).is_none());
    }

    #[test]
    fn rfc4231_case_one() {
        let mut key = [0; 32];
        key[..20].fill(0x0b);
        let hex: String = super::mac(&key, "", b"Hi There")
            .iter()
            .map(|v| format!("{v:02x}"))
            .collect();
        assert_eq!(
            hex,
            "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"
        );
    }
}
