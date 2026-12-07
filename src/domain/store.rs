pub trait ArtifactStore {
    fn bytes(&self, sha256: &str) -> Option<&[u8]>;
    fn sha256_for_path(&self, _path: &str) -> Option<&str> {
        None
    }
}
