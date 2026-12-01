use super::{CertError, SpdCertificate};
use crate::domain::data::DenseArtifact;
use sha2::{Digest, Sha256};
use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

pub struct SpdKey<'a> {
    pub matrix_sha: [u8; 32],
    pub selection_sha: [u8; 32],
    pub matrix: &'a DenseArtifact,
}
impl SpdKey<'_> {
    pub fn digest(&self, version: &str) -> String {
        let mut hash = Sha256::new();
        for value in [
            b"plumb.certificate/v1".as_slice(),
            version.as_bytes(),
            b"validated_ldlt/1",
            &self.matrix_sha,
            &self.selection_sha,
            &[u8::from(self.matrix.exact)],
        ] {
            hash.update(value);
        }
        format!("{:x}", hash.finalize())
    }
}
pub trait CertificateMemo {
    fn spd(&self, key: &SpdKey<'_>) -> Option<Arc<SpdCertificate>>;
}

#[derive(Default)]
pub struct CertificateSession<'a> {
    memo: Option<&'a dyn CertificateMemo>,
    version: &'a str,
    fresh: RefCell<BTreeMap<String, Arc<SpdCertificate>>>,
    hits: RefCell<BTreeSet<String>>,
}
impl<'a> CertificateSession<'a> {
    pub fn new(memo: &'a dyn CertificateMemo, version: &'a str) -> Self {
        Self {
            memo: Some(memo),
            version,
            ..Default::default()
        }
    }
    pub fn take_fresh(&self) -> BTreeMap<String, Arc<SpdCertificate>> {
        self.fresh.take()
    }
    pub fn take_hits(&self) -> BTreeSet<String> {
        self.hits.take()
    }
    pub(crate) fn certify(
        &self,
        source: &DenseArtifact,
        selection: &[usize],
        selected: &DenseArtifact,
    ) -> Result<Arc<SpdCertificate>, CertError> {
        let Some(memo) = self.memo else {
            return SpdCertificate::certify(selected).map(Arc::new);
        };
        let mut matrix = Sha256::new();
        for x in source.data.iter() {
            matrix.update(x.to_le_bytes());
        }
        let mut rows = Sha256::new();
        for &i in selection {
            rows.update((i as u64).to_le_bytes());
        }
        let key = SpdKey {
            matrix_sha: matrix.finalize().into(),
            selection_sha: rows.finalize().into(),
            matrix: selected,
        };
        let id = key.digest(self.version);
        if let Some(cert) = self.fresh.borrow().get(&id) {
            return Ok(cert.clone());
        }
        if let Some(cert) = memo.spd(&key)
            && cert.matches_matrix(selected)
        {
            self.hits.borrow_mut().insert(id);
            return Ok(cert);
        }
        let mut cert = SpdCertificate::certify(selected)?;
        cert.memo_key = Some(id.clone());
        let cert = Arc::new(cert);
        self.fresh.borrow_mut().insert(id, cert.clone());
        Ok(cert)
    }
}
