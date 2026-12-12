//! Declared history of a reduced file. A supplied file is checked only for byte identity.
use serde::{Deserialize, Deserializer, Serialize, de};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProvenanceFile {
    pub path: String,
    pub sha256: String,
    pub supplied: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ArtifactProvenance {
    pub script: ProvenanceFile,
    pub inputs: Vec<ProvenanceFile>,
}

fn digest(text: &str) -> bool {
    text.len() == 64 && text.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

impl ArtifactProvenance {
    pub fn files(&self) -> impl Iterator<Item = &ProvenanceFile> {
        std::iter::once(&self.script).chain(&self.inputs)
    }

    pub fn validate(&self) -> Result<(), String> {
        if self.inputs.is_empty() {
            return Err("a producer needs at least one raw input".into());
        }
        let mut paths = BTreeSet::new();
        let mut hashes = BTreeSet::new();
        for file in self.files() {
            let path = &file.path;
            if path.contains(['\\', ':'])
                || path.chars().any(char::is_control)
                || path
                    .split('/')
                    .any(|p| p.trim().is_empty() || matches!(p, "." | ".."))
            {
                return Err(format!("invalid relative provenance path `{path}`"));
            }
            if !digest(&file.sha256) {
                return Err(format!(
                    "invalid SHA-256 for `{path}`, expected 64 lowercase hexadecimal digits"
                ));
            }
            if !paths.insert(path) || !hashes.insert(&file.sha256) {
                return Err(format!("duplicate provenance path or SHA-256 for `{path}`"));
            }
        }
        Ok(())
    }
}

pub fn deserialize_provenance<'de, D: Deserializer<'de>>(
    de: D,
) -> Result<BTreeMap<String, ArtifactProvenance>, D::Error> {
    let records = BTreeMap::<String, Value>::deserialize(de)?;
    if records.is_empty() {
        return Err(de::Error::custom("empty artifact provenance"));
    }
    let mut checked = BTreeMap::new();
    for (output, value) in records {
        if !digest(&output) {
            return Err(de::Error::custom("invalid SHA-256 for reduced artifact"));
        }
        // Serde also accepts positional arrays for structs. Receipts require named fields.
        if !value["script"].is_object()
            || !value["inputs"]
                .as_array()
                .is_some_and(|files| files.iter().all(Value::is_object))
        {
            return Err(de::Error::custom("invalid reduction script or inputs"));
        }
        let record: ArtifactProvenance =
            serde_json::from_value(value).map_err(de::Error::custom)?;
        record.validate().map_err(de::Error::custom)?;
        checked.insert(output, record);
    }
    Ok(checked)
}
