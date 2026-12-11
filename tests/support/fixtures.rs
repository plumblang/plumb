//! Pinned example sources and synthetic artifacts. Bytes are addressed by exact SHA-256 only.

use super::oracle::Rat;
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::{Arc, LazyLock};

pub fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

pub fn std_dir() -> PathBuf {
    repo_root().join("std")
}

/// Every standard-library artifact pinned in `std/lock.json`, read from on-disk `std/`.
pub fn std_artifacts() -> BTreeMap<String, Vec<u8>> {
    let lock = plumb::loader::verify_embedded_std_lock().expect("HARNESS: valid embedded std lock");
    let root = std_dir();
    lock.artifacts
        .values()
        .map(|pin| {
            let bytes = fs::read(root.join(&pin.path))
                .unwrap_or_else(|e| panic!("HARNESS: cannot read std/{}: {e}", pin.path));
            (pin.path.clone(), bytes)
        })
        .collect()
}

pub fn examples_dir() -> PathBuf {
    repo_root().join("examples")
}

pub fn data_dir() -> PathBuf {
    examples_dir().join("data")
}

pub fn sha256_hex(bytes: &[u8]) -> String {
    Sha256::digest(bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

pub fn files_with_extension(dir: &Path, ext: &str) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        let entries = fs::read_dir(&d)
            .unwrap_or_else(|e| panic!("HARNESS: cannot list {}: {e}", d.display()));
        for entry in entries {
            let path = entry.expect("HARNESS: unreadable directory entry").path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().and_then(|s| s.to_str()) == Some(ext) {
                out.push(path);
            }
        }
    }
    out.sort();
    out
}

pub fn slow_examples_dir() -> PathBuf {
    examples_dir().join("slow")
}

/// Every `.plumb` file of the `examples/` workspace, as paths relative to `examples/`. Nested
/// workspaces such as `examples/slow/` have their own lockfile and are not part of it.
pub fn example_names() -> Vec<String> {
    static NAMES: LazyLock<Vec<String>> = LazyLock::new(|| {
        let root = examples_dir();
        files_with_extension(&root, "plumb")
            .iter()
            .filter(|p| {
                p.ancestors()
                    .take_while(|dir| *dir != root)
                    .all(|dir| !dir.join("plumb.lock").is_file())
            })
            .map(|p| {
                p.strip_prefix(&root)
                    .unwrap()
                    .to_string_lossy()
                    .replace('\\', "/")
            })
            .collect()
    });
    NAMES.clone()
}

/// Examples, relative to `examples/`, that together reach every checker and module-cache path;
/// cache-equivalence tests sample these while the full sweeps still check every example. The
/// first three consume upstream claims and fits that the module cache stores.
pub const REPRESENTATIVE_EXAMPLES: &[&str] = &[
    "cosmology/derivation_tower/audit.plumb",
    "cosmology/derivation_tower/growth_audit.plumb",
    "cosmology/cmb_firas_distortions.plumb",
    "nuclear/capture_combination.plumb",
    "cosmology/ode_surrogate/quintessence.plumb",
    "particle/lmu_ltau_zprime.plumb",
    "materials/synthetic_flux.plumb",
    "statistics/table_folds.plumb",
    "quantum/bell_chsh.plumb",
    "gravity/lorentz_violation.plumb",
    "gravity/static_support.plumb",
    "astronomy/frb_dm_z.plumb",
    "particle/two_higgs_doublet.plumb",
    "gravity/black_hole_entropy.plumb",
];

pub fn upstream_consumer_examples() -> &'static [&'static str] {
    &REPRESENTATIVE_EXAMPLES[..3]
}

#[track_caller]
pub fn read_example(rel: &str) -> String {
    static EXAMPLES: LazyLock<BTreeMap<String, String>> = LazyLock::new(|| {
        let root = examples_dir();
        example_names()
            .into_iter()
            .map(|rel| {
                let path = root.join(&rel);
                let text = fs::read_to_string(&path).unwrap_or_else(|e| {
                    panic!("HARNESS: cannot read example {}: {e}", path.display())
                });
                (rel, text)
            })
            .collect()
    });
    EXAMPLES.get(rel).cloned().unwrap_or_else(|| {
        let path = examples_dir().join(rel);
        fs::read_to_string(&path)
            .unwrap_or_else(|e| panic!("HARNESS: cannot read example {}: {e}", path.display()))
    })
}

pub fn shared_data_files() -> &'static BTreeMap<String, Arc<[u8]>> {
    static DATA: LazyLock<BTreeMap<String, Arc<[u8]>>> = LazyLock::new(|| {
        files_with_extension(&data_dir(), "json")
            .into_iter()
            .chain(files_with_extension(&data_dir(), "fits"))
            .chain(files_with_extension(&data_dir(), "csv"))
            .map(|p| {
                let name = p.file_name().unwrap().to_string_lossy().to_string();
                let bytes = fs::read(&p)
                    .unwrap_or_else(|e| panic!("HARNESS: cannot read {}: {e}", p.display()));
                (name, Arc::from(bytes))
            })
            .collect()
    });
    &DATA
}

/// Example data artifacts by file name.
pub fn data_files() -> BTreeMap<String, Vec<u8>> {
    shared_data_files()
        .iter()
        .map(|(k, v)| (k.clone(), v.to_vec()))
        .collect()
}

#[track_caller]
pub fn data(name: &str) -> Vec<u8> {
    shared_data_files()
        .get(name)
        .map(|b| b.to_vec())
        .unwrap_or_else(|| panic!("HARNESS: no artifact `examples/data/{name}`"))
}

#[track_caller]
pub fn json(name: &str) -> Value {
    let bytes = shared_data_files()
        .get(name)
        .unwrap_or_else(|| panic!("HARNESS: no artifact `examples/data/{name}`"));
    serde_json::from_slice(bytes).unwrap_or_else(|e| panic!("HARNESS: `{name}` is not JSON: {e}"))
}

pub fn shared_blobs() -> &'static BTreeMap<String, Arc<[u8]>> {
    static BLOBS: LazyLock<BTreeMap<String, Arc<[u8]>>> = LazyLock::new(|| {
        shared_data_files()
            .values()
            .map(|b| (sha256_hex(b), Arc::clone(b)))
            .collect()
    });
    &BLOBS
}

pub fn shared_path_pins() -> &'static BTreeMap<String, String> {
    static PINS: LazyLock<BTreeMap<String, String>> = LazyLock::new(|| {
        shared_data_files()
            .iter()
            .map(|(name, b)| (format!("data/{name}"), sha256_hex(b)))
            .collect()
    });
    &PINS
}

/// Blobs keyed by the SHA-256 of their exact bytes.
pub fn blobs() -> BTreeMap<String, Vec<u8>> {
    shared_blobs()
        .iter()
        .map(|(k, v)| (k.clone(), v.to_vec()))
        .collect()
}

/// Lockfile-style map from `"data/<name>"` to exact-byte SHA-256.
pub fn path_pins() -> BTreeMap<String, String> {
    shared_path_pins().clone()
}

pub fn render(value: &Value) -> Vec<u8> {
    let mut out = serde_json::to_vec_pretty(value).expect("HARNESS: JSON render");
    out.push(b'\n');
    out
}

/// `artifact NAME : Type` items and their `from "..."` paths, read textually.
pub fn pins(source: &str) -> Vec<(String, Option<String>)> {
    let mut out = Vec::new();
    let mut current: Option<String> = None;
    for line in source.lines() {
        let mut scan = line;
        if let Some(rest) = line.strip_prefix("artifact ") {
            let name: String = rest
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                .collect();
            current = Some(name);
            scan = rest;
        } else if !line.starts_with([' ', '\t']) && !line.trim().is_empty() {
            current = None;
        }
        if let Some(name) = &current
            && let Some(idx) = scan.find("from \"")
        {
            let after = &scan[idx + "from \"".len()..];
            if let Some(end) = after.find('"') {
                out.push((name.clone(), Some(after[..end].to_string())));
            }
        }
    }
    out
}

#[track_caller]
pub fn pin_of(source: &str, artifact: &str) -> String {
    pins(source)
        .into_iter()
        .find(|(n, _)| n == artifact)
        .and_then(|(_, path)| path)
        .unwrap_or_else(|| panic!("HARNESS: artifact `{artifact}` has no `from \"...\"` pin"))
}

#[track_caller]
fn rat_of(v: &Value) -> Rat {
    let s = v
        .as_str()
        .unwrap_or_else(|| panic!("HARNESS: `{v}` is not an exact decimal string"));
    Rat::dec(s)
}

#[track_caller]
pub fn table_column(table: &Value, column: &str) -> Vec<Rat> {
    table["rows"]
        .as_array()
        .expect("HARNESS: table without rows")
        .iter()
        .map(|row| rat_of(&row["values"][column]))
        .collect()
}

pub fn table_labels(table: &Value) -> Vec<String> {
    table["rows"]
        .as_array()
        .expect("HARNESS: table without rows")
        .iter()
        .map(|row| row["label"].as_str().unwrap_or_default().to_string())
        .collect()
}

#[track_caller]
pub fn matrix(m: &Value) -> Vec<Vec<Rat>> {
    m["entries"]
        .as_array()
        .expect("HARNESS: matrix without entries")
        .iter()
        .map(|row| {
            row.as_array()
                .expect("HARNESS: ragged matrix")
                .iter()
                .map(rat_of)
                .collect()
        })
        .collect()
}

pub fn with_axis_sha(v: &Value, sha: &str) -> Value {
    let mut v = v.clone();
    v["axis_manifest_sha256"] = Value::String(sha.to_string());
    v
}

pub fn swap_table_rows(table: &Value, i: usize, j: usize) -> Value {
    let mut t = table.clone();
    t["rows"]
        .as_array_mut()
        .expect("HARNESS: table without rows")
        .swap(i, j);
    t
}

pub fn swap_axis_items(axes: &Value, i: usize, j: usize) -> Value {
    let mut a = axes.clone();
    a["items"]
        .as_array_mut()
        .expect("HARNESS: axes without items")
        .swap(i, j);
    a
}

pub fn swap_matrix_axes(m: &Value, i: usize, j: usize) -> Value {
    let mut out = m.clone();
    out["labels"]
        .as_array_mut()
        .expect("HARNESS: matrix without labels")
        .swap(i, j);
    let rows = out["entries"]
        .as_array_mut()
        .expect("HARNESS: matrix without entries");
    rows.swap(i, j);
    for row in rows.iter_mut() {
        row.as_array_mut()
            .expect("HARNESS: ragged matrix")
            .swap(i, j);
    }
    out
}

pub fn set_table_value(table: &Value, row: usize, column: &str, value: &str) -> Value {
    let mut t = table.clone();
    t["rows"][row]["values"][column] = Value::String(value.to_string());
    t
}

pub fn set_matrix_entry(m: &Value, i: usize, j: usize, value: &str) -> Value {
    let mut out = m.clone();
    out["entries"][i][j] = Value::String(value.to_string());
    out["entries"][j][i] = Value::String(value.to_string());
    out
}

pub fn set_includes(m: &Value, includes: &[&str]) -> Value {
    let mut out = m.clone();
    out["includes"] = Value::Array(
        includes
            .iter()
            .map(|s| Value::String(s.to_string()))
            .collect(),
    );
    out
}

/// Line 1 of a UI fixture: `-- expect: P0312 host_dust#2` names the code and the anchor token
/// (optionally its N-th occurrence after the header line).
#[track_caller]
pub fn ui_expectation(text: &str) -> (String, std::ops::Range<usize>) {
    let first = text.lines().next().unwrap_or_default();
    let rest = first
        .strip_prefix("-- expect: ")
        .unwrap_or_else(|| panic!("HARNESS: UI fixture without `-- expect:` header"));
    let (code, anchor) = rest.split_once(' ').unwrap_or((rest, ""));
    let (anchor, nth) = match anchor.trim().rsplit_once('#') {
        Some((a, n)) if n.bytes().all(|b| b.is_ascii_digit()) && !n.is_empty() => {
            (a, n.parse::<usize>().unwrap())
        }
        _ => (anchor.trim(), 1),
    };
    assert!(
        !anchor.is_empty() && nth >= 1,
        "HARNESS: UI header needs an anchor token"
    );
    let body = text.find('\n').map_or(text.len(), |i| i + 1);
    let at = text[body..]
        .match_indices(anchor)
        .nth(nth - 1)
        .map(|(i, _)| i + body)
        .unwrap_or_else(|| panic!("HARNESS: anchor `{anchor}` #{nth} does not occur"));
    (code.to_string(), at..at + anchor.len())
}

/// Half-open spans overlap; an empty span counts as one byte wide.
pub fn overlaps(span: (usize, usize), anchor: &std::ops::Range<usize>) -> bool {
    let (s, e) = (span.0, span.1.max(span.0 + 1));
    s < anchor.end && anchor.start < e
}
