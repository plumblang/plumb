use crate::data::fits;

pub trait ArtifactStore {
    fn bytes(&self, sha256: &str) -> Option<&[u8]>;
    fn sha256_for_path(&self, _path: &str) -> Option<&str> {
        None
    }
    /// Whether the store computed `sha256` itself from the bytes it serves for it.
    fn hashed(&self, _sha256: &str) -> bool {
        false
    }
    /// The FITS decoding of the bytes of `sha256` with `cfg`, when the store already made it.
    fn fits(&self, _sha256: &str, _cfg: &fits::Config) -> Option<(fits::Data, usize)> {
        None
    }
}
