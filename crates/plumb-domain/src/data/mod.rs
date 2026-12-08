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

#[doc(hidden)]
pub mod deflate;
pub mod fits;
mod fits_tiles;
mod rice;

#[derive(Debug, Clone, PartialEq)]
pub struct DenseArtifact {
    pub shape: Vec<usize>,
    pub data: std::sync::Arc<[f64]>,
    pub exact: bool,
}

pub mod csv;
#[doc(hidden)]
pub mod rational;

#[derive(Clone, Debug)]
pub struct TableData {
    pub header: Vec<String>,
    pub rows: Vec<Vec<String>>,
    pub labels: Vec<String>,
    pub objects: Vec<String>,
}

struct RowIdentity {
    label_columns: Vec<usize>,
    object_column: Option<usize>,
    seen: std::collections::BTreeSet<String>,
    labels: Vec<String>,
    objects: Vec<String>,
}

impl RowIdentity {
    fn new<T: AsRef<str>>(
        header: &[T],
        labels: &[String],
        objects: Option<&str>,
    ) -> Result<Self, DataError> {
        let column = |name: &str| {
            header
                .iter()
                .position(|s| s.as_ref() == name)
                .ok_or_else(|| DataError(format!("missing column `{name}`")))
        };
        Ok(Self {
            label_columns: labels.iter().map(|s| column(s)).collect::<Result<_, _>>()?,
            object_column: objects.map(column).transpose()?,
            seen: Default::default(),
            labels: Vec::new(),
            objects: Vec::new(),
        })
    }

    fn is_metadata(&self, column: usize) -> bool {
        self.object_column == Some(column) || self.label_columns.contains(&column)
    }

    fn push<T: AsRef<str>>(
        &mut self,
        cells: &[T],
        location: std::fmt::Arguments<'_>,
    ) -> Result<(), DataError> {
        if !self.label_columns.is_empty() {
            let parts: Vec<_> = self
                .label_columns
                .iter()
                .map(|&i| cells[i].as_ref())
                .collect();
            if parts.iter().any(|s| s.trim().is_empty()) {
                return Err(DataError(format!("{location}: empty row label")));
            }
            let label = parts.join("/");
            if !self.seen.insert(label.clone()) {
                return Err(DataError(format!(
                    "{location}: duplicate row label `{label}`"
                )));
            }
            self.labels.push(label);
        }
        if let Some(i) = self.object_column {
            let object = cells[i].as_ref();
            if object.trim().is_empty() {
                return Err(DataError(format!("{location}: empty object identity")));
            }
            self.objects.push(object.to_owned());
        }
        Ok(())
    }

    fn finish(self, header: Vec<String>, rows: Vec<Vec<String>>) -> TableData {
        TableData {
            header,
            rows,
            labels: self.labels,
            objects: self.objects,
        }
    }
}
