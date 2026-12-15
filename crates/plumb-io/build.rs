use sha2::{Digest, Sha256};
use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};

const DOMAIN: &[u8] = b"plumb.build_id/v1\0";

fn main() {
    let manifest_dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR"));
    let root = manifest_dir
        .parent()
        .and_then(Path::parent)
        .expect("plumb-io lives at <workspace>/crates/plumb-io")
        .to_path_buf();
    let version = env::var("CARGO_PKG_VERSION").expect("CARGO_PKG_VERSION");

    let mut dirs = BTreeSet::new();
    let mut files = BTreeSet::new();

    for top in ["Cargo.toml", "Cargo.lock"] {
        println!("cargo:rerun-if-changed={}", root.join(top).display());
        if root.join(top).is_file() {
            files.insert(top.to_string());
        }
    }

    for tree in ["crates", "src", "std"] {
        let dir = root.join(tree);
        if dir.is_dir() {
            collect_tree(&root, &dir, &mut dirs, &mut files);
        }
    }

    for rel in dirs.iter().chain(&files) {
        println!("cargo:rerun-if-changed={}", root.join(rel).display());
    }

    let mut hasher = Sha256::new();
    hasher.update(DOMAIN);
    hash_chunk(&mut hasher, version.as_bytes());
    if !files.contains("Cargo.lock") {
        hash_chunk(&mut hasher, b"Cargo.lock\0missing");
    }
    let axis_files = axis_manifests();
    let mut axes = String::from("&[\n");
    for rel in &files {
        let bytes = fs::read(root.join(rel))
            .unwrap_or_else(|err| panic!("failed to read `{rel}` for PLUMB_BUILD_ID: {err}"));
        if axis_files.contains(rel) {
            // Bundle only the distinct role names, keyed by the exact manifest digest.
            let manifest: plumb_syntax::ir::AxesArtifact =
                plumb_domain::json::parse_json_strict(&bytes, rel).expect("standard axis manifest");
            assert_eq!(manifest.schema_version, "plumb.axis_manifest/v1");
            let roles: BTreeSet<_> = manifest
                .items
                .iter()
                .filter_map(|i| i.role.as_ref())
                .collect();
            let names = roles.into_iter().collect::<Vec<_>>();
            axes.push_str(&format!(
                "(\"{:x}\", &{names:?}),\n",
                Sha256::digest(&bytes)
            ));
        }
        hash_chunk(&mut hasher, rel.as_bytes());
        hash_chunk(&mut hasher, &bytes);
    }

    axes.push(']');
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    fs::write(out.join("axis_roles.rs"), axes).expect("write axis role index");
    let hex = format!("{:x}", hasher.finalize());
    println!("cargo:rustc-env=PLUMB_BUILD_ID={version}:{hex}");
}

fn collect_tree(
    root: &Path,
    dir: &Path,
    dirs: &mut BTreeSet<String>,
    files: &mut BTreeSet<String>,
) {
    let rel_dir = normalize_rel(root, dir);
    dirs.insert(rel_dir);

    let mut entries = fs::read_dir(dir)
        .unwrap_or_else(|err| panic!("failed to read directory `{}`: {err}", dir.display()))
        .map(|entry| entry.expect("directory entry"))
        .collect::<Vec<_>>();
    entries.sort_by_key(|entry| entry.file_name());

    for entry in entries {
        let name = entry.file_name();
        if name.to_string_lossy().starts_with('.') {
            continue;
        }
        let path = entry.path();
        let file_type = entry
            .file_type()
            .unwrap_or_else(|err| panic!("failed to stat `{}`: {err}", path.display()));
        if file_type.is_dir() {
            collect_tree(root, &path, dirs, files);
        } else if file_type.is_file() {
            files.insert(normalize_rel(root, &path));
        }
    }
}

fn normalize_rel(root: &Path, path: &Path) -> String {
    path.strip_prefix(root)
        .expect("path under workspace root")
        .to_str()
        .expect("UTF-8 repository path")
        .replace('\\', "/")
}

fn hash_chunk(hasher: &mut Sha256, bytes: &[u8]) {
    hasher.update((bytes.len() as u64).to_le_bytes());
    hasher.update(bytes);
}

fn axis_manifests() -> BTreeSet<String> {
    use plumb_syntax::ast::{ItemKind, Pin, Type};
    let mut files = BTreeSet::new();
    for file in plumb_syntax::resolve::std_modules().values() {
        for item in plumb_syntax::parser::parse(file).module.items {
            if let ItemKind::Artifact {
                ty: Type::Named { name, .. },
                pins,
                ..
            } = item.kind
                && name.text == "Axes"
            {
                for pin in pins {
                    if let Pin::From(path) = pin.node {
                        files.insert(format!("std/{}", path.value));
                    }
                }
            }
        }
    }
    files
}
