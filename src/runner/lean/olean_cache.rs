use super::{Backend, LeanFailure, Project, cached, rejected, run, save, unavailable};
use crate::evidence::sha256_hex;
use serde::Deserialize;
use serde_json::Value;
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    io::{self, Read},
    path::{Component, Path, PathBuf},
};

pub(super) fn location(private_cache: Option<&Path>) -> Option<PathBuf> {
    env::var_os("PLUMB_LEAN_OLEAN_CACHE")
        .map(PathBuf::from)
        .or_else(|| private_cache.map(|dir| dir.join("oleans")))
}

#[cfg(unix)]
pub(super) fn status(root: &Path, path: Option<&Path>, create: bool) -> Result<PathBuf, String> {
    let path = path.ok_or("no Lean module cache directory configured")?;
    if path.components().any(|c| c == Component::ParentDir) {
        return Err("Lean module cache cannot traverse parent directories".into());
    }
    let path: PathBuf = path.components().collect();
    let path = path.as_path();
    env::join_paths([path]).map_err(|e| e.to_string())?;
    match path.symlink_metadata() {
        Ok(meta) if meta.is_symlink() => {
            return Err(
                "Lean module cache cannot be a symlink or traverse symlinks inside it".into(),
            );
        }
        Ok(_) => (),
        Err(e) if e.kind() == io::ErrorKind::NotFound => (),
        Err(e) => return Err(e.to_string()),
    }
    let home = env::var_os("HOME").map(PathBuf::from);
    let dir = super::validate_cache_path(root, path, home.as_deref(), create)?;
    env::join_paths([&dir]).map_err(|e| e.to_string())?;
    if let Ok(meta) = dir.metadata() {
        use std::os::unix::fs::PermissionsExt;
        if meta.permissions().mode() & 0o7777 != 0o700 {
            return Err("Lean module cache requires permissions 0700".into());
        }
    }
    Ok(dir)
}

#[cfg(not(unix))]
pub(super) fn status(_root: &Path, _path: Option<&Path>, _create: bool) -> Result<PathBuf, String> {
    Err("Lean module cache requires a Unix filesystem".into())
}

fn key(value: impl serde::Serialize) -> String {
    sha256_hex(&serde_json::to_vec(&value).expect("cache key serializes"))
}

pub(super) fn toolchain_version(backend: &Backend) -> Option<&str> {
    let version = backend
        .version
        .strip_prefix("Lean (version ")?
        .split([',', ')'])
        .next()?
        .trim();
    (version.starts_with("4.")
        && version
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b".-_".contains(&b)))
    .then_some(version)
}

pub(super) fn dependencies(
    cache: &Path,
    backend: &Backend,
    project: &Project<'_>,
    manifest: &Value,
) -> Option<Vec<PathBuf>> {
    let packages = manifest["packages"].as_array().filter(|p| !p.is_empty())?;
    let version = toolchain_version(backend)?;
    let manifest_hash = sha256_hex(project.files["lake-manifest.json"]);
    let bundle = Path::new("manifests")
        .join(manifest_hash)
        .join(version)
        .join("lib/lean");
    if let Some(lib) = library(cache, &bundle) {
        return Some(vec![lib]);
    }
    packages
        .iter()
        .map(|package| {
            if package["type"] != "git" {
                return None;
            }
            let name = package["name"].as_str()?;
            let revision = package["rev"].as_str().filter(|rev| {
                rev.len() == 40
                    && rev
                        .bytes()
                        .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
            })?;
            let path = Path::new("packages")
                .join(name)
                .join(revision)
                .join(version)
                .join("lib/lean");
            library(cache, &path)
        })
        .collect()
}

const LAKE_BUILD_LIB: &str = ".lake/build/lib/lean";
const LAKE_PACKAGES: &str = ".lake/packages";

#[derive(Default)]
pub(super) struct LocalLibraries {
    pub own: Option<PathBuf>,
    pub dependencies: Vec<PathBuf>,
}

pub(super) fn workspace_libraries(
    project: &Path,
    manifest: Option<&Value>,
) -> io::Result<LocalLibraries> {
    let library = |package: &Path| -> io::Result<Option<PathBuf>> {
        let Some(lib) = workspace_dir(package, Path::new(LAKE_BUILD_LIB))? else {
            return Ok(None);
        };
        Ok(contains_olean(&module_files(&lib)?).then_some(lib))
    };
    let mut pending = Vec::new();
    let scan_packages = |base: &Path, relative: &Path, queue: &mut Vec<PathBuf>| {
        if let Some(packages) = workspace_dir(base, relative)? {
            for entry in fs::read_dir(packages)? {
                let entry = entry?;
                let kind = entry.file_type()?;
                if kind.is_symlink() {
                    return Err(unsafe_entry());
                }
                if kind.is_dir() {
                    queue.push(entry.path());
                }
            }
        }
        Ok(())
    };
    let own = library(project)?;
    scan_packages(project, Path::new(LAKE_PACKAGES), &mut pending)?;
    if let Some(manifest) = manifest {
        if let Some(dir) = manifest["packagesDir"]
            .as_str()
            .filter(|dir| *dir != LAKE_PACKAGES)
        {
            scan_packages(project, Path::new(dir), &mut pending)?;
        }
        let packages_dir = manifest["packagesDir"].as_str().unwrap_or(LAKE_PACKAGES);
        for package in manifest["packages"].as_array().into_iter().flatten() {
            let base = package["dir"].as_str().map_or_else(
                || Path::new(packages_dir).join(package["name"].as_str().unwrap()),
                PathBuf::from,
            );
            let package_dir = match package["subDir"].as_str() {
                Some(subdir) => base.join(subdir),
                None => base,
            };
            if let Some(path) = workspace_dir(project, &package_dir)? {
                pending.push(path);
            }
        }
    }
    let mut seen = BTreeSet::new();
    let mut dependencies = BTreeSet::new();
    while let Some(package) = pending.pop() {
        if seen.insert(package.clone()) {
            if let Some(lib) = library(&package)? {
                dependencies.insert(lib);
            }
            scan_packages(&package, Path::new(LAKE_PACKAGES), &mut pending)?;
        }
    }
    Ok(LocalLibraries {
        own,
        dependencies: dependencies.into_iter().collect(),
    })
}

fn workspace_dir(root: &Path, relative: &Path) -> io::Result<Option<PathBuf>> {
    let mut path = root.to_owned();
    for part in relative.components() {
        let Component::Normal(name) = part else {
            return Err(unsafe_entry());
        };
        path.push(name);
        match path.symlink_metadata() {
            Ok(meta) if meta.is_dir() => (),
            Ok(_) => return Err(unsafe_entry()),
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e),
        }
    }
    if path.canonicalize()? != path {
        return Err(unsafe_entry());
    }
    Ok(Some(path))
}

pub(super) fn standalone_library(cache: &Path) -> Option<PathBuf> {
    library(cache, Path::new("lib/lean"))
}

pub(super) fn has_module(libs: &[PathBuf], module: &str) -> bool {
    let path = format!("{}.olean", module.replace('.', "/"));
    libs.iter().any(|dir| dir.join(&path).is_file())
}

fn directory(root: &Path, relative: &Path) -> Option<PathBuf> {
    if !root.symlink_metadata().ok()?.is_dir() {
        return None;
    }
    let mut dir = root.to_path_buf();
    for part in relative.components() {
        let Component::Normal(name) = part else {
            return None;
        };
        dir.push(name);
        if !dir.symlink_metadata().ok()?.is_dir() || dir.join(".git").symlink_metadata().is_ok() {
            return None;
        }
    }
    Some(dir)
}

fn unsafe_entry() -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, "unsafe Lean library entry")
}

fn module_files(dir: &Path) -> io::Result<Vec<PathBuf>> {
    let mut files = Vec::new();
    let mut dirs = vec![dir.to_path_buf()];
    while let Some(dir) = dirs.pop() {
        if !dir.symlink_metadata()?.is_dir() {
            return Err(unsafe_entry());
        }
        for entry in fs::read_dir(dir)? {
            let entry = entry?;
            let kind = entry.file_type()?;
            let name = entry.file_name();
            if name == ".git" || !(kind.is_file() || kind.is_dir()) {
                return Err(unsafe_entry());
            }
            if kind.is_dir() {
                dirs.push(entry.path());
            } else if name.to_str().is_some_and(|name| {
                [
                    ".olean",
                    ".olean.private",
                    ".olean.server",
                    ".ir",
                    ".ir.sig",
                ]
                .iter()
                .any(|suffix| name.ends_with(suffix))
            }) {
                files.push(entry.path());
            }
        }
    }
    Ok(files)
}

fn open_module(path: &Path) -> io::Result<fs::File> {
    if !path.symlink_metadata()?.is_file() {
        return Err(unsafe_entry());
    }
    let file = fs::File::open(path)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let opened = file.metadata()?;
        let current = path.symlink_metadata()?;
        if !current.is_file() || (opened.dev(), opened.ino()) != (current.dev(), current.ino()) {
            return Err(unsafe_entry());
        }
    }
    Ok(file)
}

pub(super) fn digest(libs: &[PathBuf]) -> io::Result<Option<String>> {
    if libs.is_empty() {
        return Ok(None);
    }
    let mut pins = Vec::new();
    let mut bytes = Vec::new();
    for (i, lib) in libs.iter().enumerate() {
        for path in module_files(lib)? {
            let relative = path
                .strip_prefix(lib)
                .ok()
                .and_then(Path::to_str)
                .ok_or_else(unsafe_entry)?;
            bytes.clear();
            open_module(&path)?.read_to_end(&mut bytes)?;
            pins.push((i, relative.to_owned(), sha256_hex(&bytes)));
        }
    }
    pins.sort_unstable();
    Ok(Some(key(pins)))
}

fn contains_olean(files: &[PathBuf]) -> bool {
    files
        .iter()
        .any(|p| p.extension().is_some_and(|e| e == "olean"))
}

fn library(cache: &Path, relative: &Path) -> Option<PathBuf> {
    let dir = directory(cache, relative)?;
    contains_olean(&module_files(&dir).ok()?).then_some(dir)
}

pub(super) fn build_key(backend: &Backend, project: &Project<'_>) -> PathBuf {
    let pins: Vec<_> = project
        .files
        .iter()
        .map(|(name, bytes)| (name, sha256_hex(bytes)))
        .collect();
    Path::new("builds").join(key((
        "lake-build-with-provenance",
        &backend.version,
        &backend.identity,
        &project.module,
        pins,
    )))
}

pub(super) struct CachedBuild {
    pub libraries: Vec<PathBuf>,
    pub lake_packages: Option<String>,
}

pub(super) fn warm_build(cache: &Path, entry: &Path, module: &str) -> Option<CachedBuild> {
    let dir = directory(cache, entry)?;
    let (count, lake_packages) = cached::<(usize, Option<String>)>(Some(&dir), "provenance")?;
    if fs::read_dir(dir).ok()?.count() != count.checked_add(1)? {
        return None;
    }
    let libraries: Vec<_> = (0..count)
        .map(|i| library(cache, &entry.join(i.to_string())))
        .collect::<Option<_>>()?;
    has_module(&libraries, module).then_some(CachedBuild {
        libraries,
        lake_packages,
    })
}

pub(super) fn save_build(
    cache: &Path,
    entry: &Path,
    libs: &[PathBuf],
    lake_packages: Option<&str>,
) -> Option<()> {
    let builds = entry.parent()?;
    match fs::create_dir(cache.join(builds)) {
        Ok(()) => (),
        Err(e) if e.kind() == io::ErrorKind::AlreadyExists => (),
        Err(_) => return None,
    }
    let builds = directory(cache, builds)?;
    let tmp = tempfile::tempdir_in(builds).ok()?;
    let mut i = 0_usize;
    for lib in libs {
        let files = module_files(lib).ok()?;
        if !contains_olean(&files) {
            continue;
        }
        for path in files {
            let dest = tmp
                .path()
                .join(i.to_string())
                .join(path.strip_prefix(lib).ok()?);
            fs::create_dir_all(dest.parent()?).ok()?;
            io::copy(
                &mut open_module(&path).ok()?,
                &mut fs::File::create_new(dest).ok()?,
            )
            .ok()?;
        }
        i += 1;
    }
    save(Some(tmp.path()), "provenance", &(i, lake_packages))?;
    // A concurrent build can win publication. Readers only see complete entries.
    fs::rename(tmp.path(), cache.join(entry)).ok()
}

const CHECK_LAKE_CONFIG: &str = r#"
import Lake.Toml

open Lean Lake.Toml

def supportsDirectCompile (input : String) : IO Bool := do
  let .ok config ← (loadToml (Parser.mkInputContext input "lakefile.toml")).toBaseIO
    | return false
  let string : Value → Bool := fun | .string _ _ => true | _ => false
  let tables := fun (allowed : List Name) (v : Value) => match v with
    | .array _ entries => entries.all fun
      | .table _ t => (t.find? `name).isSome &&
        t.fold (fun ok k v => ok && allowed.contains k && string v) true
      | _ => false
    | _ => false
  return (config.find? `name).isSome && config.fold (fun ok k v => ok &&
    match k, v with
    | `name, _ | `version, _ => string v
    | `defaultTargets, .array _ entries => entries.all string
    | `lean_lib, _ => tables [`name] v
    | `require, _ => tables [`name, `scope, `git, `rev, `subDir, `path, `version] v
    | _, _ => false) true

def main : IO Unit := do
  IO.println (← supportsDirectCompile (← IO.FS.readFile "lakefile.toml"))
"#;

pub(super) fn supports_direct_compile(
    backend: &Backend,
    project: &Project<'_>,
    cache: Option<&Path>,
) -> bool {
    if project.files.contains_key("lakefile.lean") {
        return false;
    }
    let Some(config) = project.files.get("lakefile.toml") else {
        return false;
    };
    let memo = key((
        "lake-config",
        &backend.identity,
        sha256_hex(CHECK_LAKE_CONFIG.as_bytes()),
        sha256_hex(config),
    ));
    if let Some(allowed) = cached(cache, &memo) {
        return allowed;
    }
    let check = || -> Result<bool, LeanFailure> {
        let tmp = tempfile::tempdir().map_err(unavailable)?;
        let stage = tmp.path().canonicalize().map_err(unavailable)?;
        fs::write(stage.join("lakefile.toml"), config).map_err(unavailable)?;
        fs::write(stage.join("CheckLakeConfig.lean"), CHECK_LAKE_CONFIG).map_err(unavailable)?;
        let output = run(backend
            .command(&backend.lean, &stage, true, None)
            .args(["--run", "CheckLakeConfig.lean"]))?;
        output.trim().parse::<bool>().map_err(unavailable)
    };
    match check() {
        Ok(allowed) => {
            save(cache, &memo, &allowed);
            allowed
        }
        Err(_) => false,
    }
}

#[derive(Deserialize)]
struct ImportReport {
    imports: Vec<SourceImports>,
}

#[derive(Deserialize)]
struct SourceImports {
    result: Option<ImportHeader>,
    #[serde(default)]
    errors: Vec<String>,
}

#[derive(Deserialize)]
struct ImportHeader {
    imports: Vec<Import>,
}

#[derive(Deserialize)]
struct Import {
    module: String,
}

pub(super) fn compile_project(
    backend: &Backend,
    dir: &Path,
    project: &Project<'_>,
    deps: &[PathBuf],
) -> Result<PathBuf, LeanFailure> {
    let sources: BTreeMap<_, _> = project
        .files
        .keys()
        .filter_map(|file| {
            let module = file.strip_suffix(".lean")?;
            (module != "lakefile").then(|| (module.replace('/', "."), file))
        })
        .collect();
    if !sources.contains_key(&project.module) {
        return Err(rejected(
            "Lean target module has no source at the Lake project root",
        ));
    }
    let build = dir.join(".lake/plumb");
    let search = backend.search_path(std::iter::once(&build).chain(deps))?;
    let mut active = BTreeSet::new();
    let mut compiled = BTreeSet::new();
    let mut pending = vec![(project.module.clone(), false)];
    while let Some((module, ready)) = pending.pop() {
        if compiled.contains(&module) {
            continue;
        }
        let source = sources[&module];
        if !ready {
            if !active.insert(module.clone()) {
                return Err(rejected("cyclic Lean project imports"));
            }
            pending.push((module, true));
            pending.extend(
                source_imports(backend, dir, source)?
                    .into_iter()
                    .filter(|dep| sources.contains_key(dep))
                    .map(|dep| (dep, false)),
            );
            continue;
        }
        let output = build.join(Path::new(source).with_extension("olean"));
        fs::create_dir_all(output.parent().unwrap()).map_err(unavailable)?;
        super::run_mounted(
            backend
                .command_with_ro_dirs(&backend.lean, dir, true, Some(&build), deps)
                .env("LEAN_PATH", &search)
                .arg("-o")
                .arg(output)
                .arg(dir.join(source)),
            deps,
        )?;
        active.remove(&module);
        compiled.insert(module);
    }
    Ok(build)
}

fn source_imports(backend: &Backend, dir: &Path, source: &str) -> Result<Vec<String>, LeanFailure> {
    let path = dir.join(source);
    let output = run(backend
        .command(&backend.lean, dir, true, None)
        .args(["--deps", "--deps-json"])
        .arg(&path))
    .map_err(|err| match err {
        LeanFailure::Blocked(crate::domain::RefusalReason::DomainViolation, _) => {
            unavailable("Lean --deps --deps-json could not inspect the project imports")
        }
        other => other,
    })?;
    let report: ImportReport =
        serde_json::from_str(&output).map_err(|_| unavailable("invalid Lean import report"))?;
    let [header] = <[_; 1]>::try_from(report.imports)
        .map_err(|_| unavailable("incomplete Lean import report"))?;
    let Some(header) = header.result else {
        let prefix = format!("{}:", path.display());
        return Err(
            if header.errors.iter().any(|error| error.starts_with(&prefix)) {
                rejected(format!("Lean could not parse imports in {source}"))
            } else {
                unavailable("Lean could not read the staged import source")
            },
        );
    };
    Ok(header.imports.into_iter().map(|i| i.module).collect())
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;
    use crate::domain::RefusalReason;
    use std::os::unix::fs::PermissionsExt;

    #[test]
    fn import_inspection_is_lazy_and_tool_failures_are_unavailable() {
        let stage = tempfile::tempdir().unwrap();
        let dir = stage.path();
        let lean = dir.join("lean");
        fs::write(&lean, concat!(
            "#!/bin/sh\n",
            "if [ \"$1\" = --deps ]; then\n",
            "  case \"$#:$3\" in\n",
            "    3:*/Demo.lean) echo '{\"imports\":[{\"result\":{\"imports\":[{\"module\":\"Helper\"}]}}]}' ;;\n",
            "    3:*/Helper.lean) echo '{\"imports\":[{\"result\":{\"imports\":[]}}]}' ;;\n",
            "    *) echo 'unsupported option --deps-json' >&2; exit 1 ;;\n",
            "  esac\n",
            "else touch \"$2\"; fi\n",
        )).unwrap();
        fs::set_permissions(&lean, fs::Permissions::from_mode(0o700)).unwrap();
        let backend = Backend {
            lean,
            lake: None,
            bwrap: None,
            namespace: None,
            sandbox_exec: None,
            identity: String::new(),
            version: String::new(),
            mode: String::new(),
        };
        let project = Project {
            relative: "project",
            root: None,
            module: "Demo".into(),
            theorem: String::new(),
            files: ["Demo.lean", "Helper.lean", "Unused.lean"]
                .into_iter()
                .map(|path| (path.into(), b"".as_slice()))
                .collect(),
        };
        let build = compile_project(&backend, dir, &project, &[]).unwrap();
        assert!(build.join("Helper.olean").is_file());
        assert!(build.join("Demo.olean").is_file());
        assert!(!build.join("Unused.olean").exists());
        assert!(matches!(
            source_imports(&backend, dir, "Unused.lean"),
            Err(LeanFailure::Blocked(RefusalReason::BackendUnavailable, _))
        ));
    }

    #[test]
    fn empty_library_directories_do_not_leave_gaps_in_warm_builds() {
        let dir = tempfile::tempdir().unwrap();
        let empty = dir.path().join("empty");
        let lib = dir.path().join("lib");
        fs::create_dir(&empty).unwrap();
        fs::create_dir(&lib).unwrap();
        fs::write(lib.join("Demo.olean"), b"synthetic cache bytes").unwrap();
        let entry = Path::new("builds/key");
        save_build(dir.path(), entry, &[empty, lib], Some("dep")).unwrap();
        let result = warm_build(dir.path(), entry, "Demo").unwrap();
        assert_eq!(result.libraries, [dir.path().join("builds/key/0")]);
        assert_eq!(result.lake_packages.as_deref(), Some("dep"));
    }
}
