#[derive(Debug, thiserror::Error)]
#[error("{0}")]
pub struct DataError(pub String);

pub fn reject_lfs_pointer(bytes: &[u8]) -> Result<(), DataError> {
    if bytes.len() < 1024 && bytes.starts_with(b"version https://git-lfs.github.com/spec/v1") {
        return Err(DataError(
            "Git LFS pointer: run `git lfs pull` to fetch the artifact bytes".into(),
        ));
    }
    Ok(())
}
