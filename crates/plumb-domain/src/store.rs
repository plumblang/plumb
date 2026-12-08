pub trait ArtifactStore {
    fn bytes(&self, sha256: &str) -> Option<&[u8]>;
    fn sha256_for_path(&self, _path: &str) -> Option<&str> {
        None
    }
    /// Whether the store computed `sha256` itself from the bytes it serves for it.
    fn hashed(&self, _sha256: &str) -> bool {
        false
    }
}
