use crate::domain::{
    ArtifactDescriptor, AxisManifest, EntryRef, ReferenceEntry, RunSpec, ScopeProfile,
};
use crate::evidence::sha256_hex;
use serde::de::{self, DeserializeSeed, MapAccess, SeqAccess, Visitor};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};
use thiserror::Error;

pub const SUPPORTED_SCHEMA_PREFIX: &str = "plumb.";

#[derive(Debug, Error)]
pub enum CatalogueError {
    #[error("i/o error at {path}: {source}")]
    Io {
        path: String,
        #[source]
        source: std::io::Error,
    },
    #[error("duplicate JSON key `{key}` in {path}")]
    DuplicateJsonKey { path: String, key: String },
    #[error("invalid JSON in {path}: {source}")]
    Json {
        path: String,
        #[source]
        source: serde_json::Error,
    },
    #[error("unsupported schema version `{found}` in {path} (expected `{expected}`)")]
    SchemaVersion {
        path: String,
        expected: String,
        found: String,
    },
    #[error("lockfile hash mismatch for `{key}`: expected {expected}, got {actual}")]
    LockHashMismatch {
        key: String,
        expected: String,
        actual: String,
    },
    #[error("lockfile missing entry for `{key}` ({path})")]
    MissingLockEntry { key: String, path: String },
    #[error("artifact `{id}` hash mismatch: expected {expected}, got {actual}")]
    ArtifactHashMismatch {
        id: String,
        expected: String,
        actual: String,
    },
    #[error("missing reference `{kind}:{id}`")]
    MissingReference { kind: String, id: String },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CatalogueLock {
    pub schema_version: String,
    pub entries: BTreeMap<String, LockedFile>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LockedFile {
    pub path: String,
    pub sha256: String,
    pub byte_length: u64,
}

#[derive(Debug, Clone, Default)]
pub struct Catalogue {
    pub root: PathBuf,
    pub entries: BTreeMap<EntryRef, ReferenceEntry>,
    pub scopes: BTreeMap<(String, u32), ScopeProfile>,
    pub artifacts: BTreeMap<String, ArtifactDescriptor>,
    pub axes: BTreeMap<String, AxisManifest>,
    pub entry_digests: BTreeMap<EntryRef, String>,
}

struct DuplicateKeyChecker;

impl<'de> DeserializeSeed<'de> for DuplicateKeyChecker {
    type Value = ();

    fn deserialize<D>(self, deserializer: D) -> Result<Self::Value, D::Error>
    where
        D: de::Deserializer<'de>,
    {
        deserializer.deserialize_any(DuplicateKeyVisitor)
    }
}

struct DuplicateKeyVisitor;

impl<'de> Visitor<'de> for DuplicateKeyVisitor {
    type Value = ();

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("any valid JSON value without duplicate object keys")
    }

    fn visit_bool<E>(self, _: bool) -> Result<(), E> {
        Ok(())
    }
    fn visit_i64<E>(self, _: i64) -> Result<(), E> {
        Ok(())
    }
    fn visit_u64<E>(self, _: u64) -> Result<(), E> {
        Ok(())
    }
    fn visit_f64<E>(self, _: f64) -> Result<(), E> {
        Ok(())
    }
    fn visit_str<E>(self, _: &str) -> Result<(), E> {
        Ok(())
    }
    fn visit_unit<E>(self) -> Result<(), E> {
        Ok(())
    }
    fn visit_none<E>(self) -> Result<(), E> {
        Ok(())
    }
    fn visit_some<D>(self, deserializer: D) -> Result<(), D::Error>
    where
        D: de::Deserializer<'de>,
    {
        DuplicateKeyChecker.deserialize(deserializer)
    }

    fn visit_seq<A>(self, mut seq: A) -> Result<(), A::Error>
    where
        A: SeqAccess<'de>,
    {
        while seq.next_element_seed(DuplicateKeyChecker)?.is_some() {}
        Ok(())
    }

    fn visit_map<A>(self, mut map: A) -> Result<(), A::Error>
    where
        A: MapAccess<'de>,
    {
        let mut seen = BTreeSet::new();
        while let Some(key) = map.next_key::<String>()? {
            if !seen.insert(key.clone()) {
                return Err(de::Error::custom(format!("DUPLICATE_KEY:{key}")));
            }
            map.next_value_seed(DuplicateKeyChecker)?;
        }
        Ok(())
    }
}

// serde_json defaults to last-key-wins; reject duplicate keys before typed decoding.
pub fn parse_json_strict<T: for<'de> Deserialize<'de>>(
    bytes: &[u8],
    path_label: &str,
) -> Result<T, CatalogueError> {
    let mut de = serde_json::Deserializer::from_slice(bytes);
    if let Err(err) = DuplicateKeyChecker.deserialize(&mut de) {
        let msg = err.to_string();
        if let Some(rest) = msg.split("DUPLICATE_KEY:").nth(1) {
            let key = rest.split_whitespace().next().unwrap_or(rest).to_string();
            return Err(CatalogueError::DuplicateJsonKey {
                path: path_label.to_string(),
                key,
            });
        }
        return Err(CatalogueError::Json {
            path: path_label.to_string(),
            source: err,
        });
    }
    serde_json::from_slice(bytes).map_err(|source| CatalogueError::Json {
        path: path_label.to_string(),
        source,
    })
}

pub fn load_run_spec(path: &Path) -> Result<(RunSpec, String), CatalogueError> {
    let bytes = fs::read(path).map_err(|source| CatalogueError::Io {
        path: path.display().to_string(),
        source,
    })?;
    let spec: RunSpec = parse_json_strict(&bytes, &path.display().to_string())?;
    if spec.schema_version != "plumb.run_spec/v0" {
        return Err(CatalogueError::SchemaVersion {
            path: path.display().to_string(),
            expected: "plumb.run_spec/v0".to_string(),
            found: spec.schema_version,
        });
    }
    Ok((spec, sha256_hex(&bytes)))
}

pub fn load_catalogue(root: &Path) -> Result<Catalogue, CatalogueError> {
    let mut cat = Catalogue {
        root: root.to_path_buf(),
        ..Default::default()
    };

    let lock_path = root.join("lock.json");
    let lock: Option<CatalogueLock> = if lock_path.exists() {
        let bytes = fs::read(&lock_path).map_err(|source| CatalogueError::Io {
            path: lock_path.display().to_string(),
            source,
        })?;
        let parsed: CatalogueLock = parse_json_strict(&bytes, &lock_path.display().to_string())?;
        if parsed.schema_version != "plumb.catalogue_lock/v0" {
            return Err(CatalogueError::SchemaVersion {
                path: lock_path.display().to_string(),
                expected: "plumb.catalogue_lock/v0".to_string(),
                found: parsed.schema_version,
            });
        }
        Some(parsed)
    } else {
        None
    };

    let entries_dir = root.join("entries");
    if entries_dir.exists() {
        for file in collect_json_files(&entries_dir)? {
            let bytes = fs::read(&file).map_err(|source| CatalogueError::Io {
                path: file.display().to_string(),
                source,
            })?;
            let digest = sha256_hex(&bytes);
            let entry: ReferenceEntry = parse_json_strict(&bytes, &file.display().to_string())?;
            if entry.schema_version != "plumb.reference_entry/v0" {
                return Err(CatalogueError::SchemaVersion {
                    path: file.display().to_string(),
                    expected: "plumb.reference_entry/v0".to_string(),
                    found: entry.schema_version,
                });
            }
            let key = format!("{}@v{}", entry.id, entry.revision);
            if let Some(ref lock) = lock {
                let Some(locked) = lock.entries.get(&key) else {
                    return Err(CatalogueError::MissingLockEntry {
                        key,
                        path: file.display().to_string(),
                    });
                };
                if locked.sha256 != digest {
                    return Err(CatalogueError::LockHashMismatch {
                        key,
                        expected: locked.sha256.clone(),
                        actual: digest,
                    });
                }
            }
            let eref = EntryRef {
                id: entry.id.clone(),
                revision: entry.revision,
            };
            cat.entry_digests.insert(eref.clone(), digest);
            cat.entries.insert(eref, entry);
        }
    }

    let scopes_dir = root.join("scopes");
    if scopes_dir.exists() {
        for file in collect_json_files(&scopes_dir)? {
            let bytes = fs::read(&file).map_err(|source| CatalogueError::Io {
                path: file.display().to_string(),
                source,
            })?;
            let scope: ScopeProfile = parse_json_strict(&bytes, &file.display().to_string())?;
            if scope.schema_version != "plumb.scope_profile/v0" {
                return Err(CatalogueError::SchemaVersion {
                    path: file.display().to_string(),
                    expected: "plumb.scope_profile/v0".to_string(),
                    found: scope.schema_version,
                });
            }
            cat.scopes.insert((scope.id.clone(), scope.revision), scope);
        }
    }

    let fixtures_dir = root.join("fixtures");
    if fixtures_dir.exists() {
        for file in collect_json_files(&fixtures_dir)? {
            let name = file.file_name().and_then(|s| s.to_str()).unwrap_or("");
            let bytes = fs::read(&file).map_err(|source| CatalogueError::Io {
                path: file.display().to_string(),
                source,
            })?;
            if name.ends_with(".artifact.json") {
                let desc: ArtifactDescriptor =
                    parse_json_strict(&bytes, &file.display().to_string())?;
                if desc.schema_version != "plumb.artifact/v0" {
                    return Err(CatalogueError::SchemaVersion {
                        path: file.display().to_string(),
                        expected: "plumb.artifact/v0".to_string(),
                        found: desc.schema_version,
                    });
                }
                if let Some(ref rel_path) = desc.path {
                    let target = root.join(rel_path);
                    let target_bytes = fs::read(&target).map_err(|source| CatalogueError::Io {
                        path: target.display().to_string(),
                        source,
                    })?;
                    let actual = sha256_hex(&target_bytes);
                    if actual != desc.sha256 {
                        return Err(CatalogueError::ArtifactHashMismatch {
                            id: desc.id,
                            expected: desc.sha256,
                            actual,
                        });
                    }
                }
                cat.artifacts.insert(desc.id.clone(), desc);
            } else if name.ends_with(".axes.json") {
                let axis: AxisManifest = parse_json_strict(&bytes, &file.display().to_string())?;
                if axis.schema_version != "plumb.axis_manifest/v0" {
                    return Err(CatalogueError::SchemaVersion {
                        path: file.display().to_string(),
                        expected: "plumb.axis_manifest/v0".to_string(),
                        found: axis.schema_version,
                    });
                }
                cat.axes.insert(axis.id.clone(), axis);
            }
        }
    }

    Ok(cat)
}

fn collect_json_files(dir: &Path) -> Result<Vec<PathBuf>, CatalogueError> {
    let mut out = Vec::new();
    collect_recursive(dir, &mut out)?;
    out.sort();
    Ok(out)
}

fn collect_recursive(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), CatalogueError> {
    for entry in fs::read_dir(dir).map_err(|source| CatalogueError::Io {
        path: dir.display().to_string(),
        source,
    })? {
        let entry = entry.map_err(|source| CatalogueError::Io {
            path: dir.display().to_string(),
            source,
        })?;
        let path = entry.path();
        if path.is_dir() {
            collect_recursive(&path, out)?;
        } else if path.extension().and_then(|s| s.to_str()) == Some("json") {
            out.push(path);
        }
    }
    Ok(())
}
