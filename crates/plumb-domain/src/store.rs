use crate::data::fits;

pub trait ArtifactStore {
    fn bytes(&self, sha256: &str) -> Option<&[u8]>;
    fn sha256_for_path(&self, _path: &str) -> Option<&str> {
        None
    }
    /// Whether the bytes served for `sha256` have already been verified against that digest.
    fn digest_verified(&self, _sha256: &str) -> bool {
        false
    }
    /// The FITS decoding of the bytes of `sha256` with `cfg`, when the store already made it.
    fn fits(&self, _sha256: &str, _cfg: &fits::Config) -> Option<(fits::Data, usize)> {
        None
    }
}
