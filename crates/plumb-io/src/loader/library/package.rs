use super::*;
use plumb_syntax::resolve::item_name;

#[derive(Debug, Serialize)]
pub struct Library {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub archive_sha256: Option<String>,
    pub modules: BTreeMap<String, ModuleInfo>,
    pub artifacts: BTreeMap<String, LockedArtifact>,
}

#[derive(Debug, Serialize)]
pub struct ModuleInfo {
    pub path: String,
    pub sha256: String,
    pub imports: Vec<String>,
    pub description: String,
    pub declarations: Vec<String>,
}

fn empty() -> Lockfile {
    Lockfile {
        schema_version: LOCK_SCHEMA.into(),
        modules: BTreeMap::new(),
        artifacts: BTreeMap::new(),
    }
}

// Include each imported namespace as a unit. A later install must not be able to
// fill in a missing module, change an import or mix revisions of a dependency.
fn select(lock: &Lockfile, requested: Option<&str>) -> Result<Lockfile, LoaderError> {
    let mut groups = BTreeMap::<_, Vec<_>>::new();
    for (name, pin) in &lock.modules {
        if is_vendor(name) {
            groups.entry(owner(name)?).or_default().push((name, pin));
        }
    }
    let mut pending = match requested {
        Some(ns) => BTreeSet::from([namespace(ns)?]),
        None => groups.keys().copied().collect(),
    };
    let mut result = empty();
    let mut seen = BTreeSet::new();
    while let Some(ns) = pending.pop_first() {
        if !seen.insert(ns) {
            continue;
        }
        let modules = groups.get(ns).ok_or_else(|| {
            invalid(format!("no locked modules under vendor/{ns}/. Run `plumb library list` to see available imports."))
        })?;
        for &(name, pin) in modules {
            verify_workspace_module_pin(Path::new(""), name, pin)?;
            if path_owner(&pin.path)? != ns {
                return Err(invalid(format!("wrong namespace for `{}`", pin.path)));
            }
            for import in &pin.imports {
                if is_std_module(import) {
                    if !embedded_std()?.modules.contains_key(import) {
                        return Err(invalid(format!(
                            "unknown standard library import `{import}` in `{name}`"
                        )));
                    }
                } else {
                    pending.insert(owner(import)?);
                }
            }
            for key in &pin.artifacts {
                let artifact = lock
                    .artifacts
                    .get(key)
                    .filter(|a| a.path == *key)
                    .ok_or_else(|| LoaderError::UnpinnedArtifact {
                        module: name.clone(),
                        artifact: key.clone(),
                    })?;
                if path_owner(key)? != ns || key.ends_with(".plumb") {
                    return Err(invalid(format!(
                        "data file `{key}` does not belong to `{name}`"
                    )));
                }
                result.artifacts.insert(key.clone(), artifact.clone());
            }
            result.modules.insert(name.clone(), pin.clone());
        }
    }
    check_dependencies(&result)?;
    Ok(result)
}

struct Package {
    archive_sha256: Option<String>,
    lock: Lockfile,
    modules: BTreeMap<String, SourceFile>,
    store: MemoryStore,
}

impl Package {
    fn open(
        source: &Path,
        ns: Option<&str>,
        expected_sha256: Option<&str>,
    ) -> Result<Self, LoaderError> {
        let kind = io_at(source, source.symlink_metadata())?.file_type();
        let unpacked;
        let (root, archive_sha256) = if kind.is_file() {
            let (dir, digest) = archive::read(source, expected_sha256)?;
            unpacked = dir;
            (canonical_root(unpacked.path())?, Some(digest))
        } else if kind.is_dir() {
            if expected_sha256.is_some() {
                return Err(invalid(
                    "--sha256 requires a library tar. Omit it for folders.",
                ));
            }
            (canonical_root(source)?, None)
        } else {
            return Err(LoaderError::InvalidPath(source.to_owned()));
        };
        let original = load_existing_lockfile(&root, WORKSPACE_LOCK)?.map(|(lock, _)| lock)
            .ok_or_else(|| invalid(format!("missing plumb.lock in `{}`. Run `plumb lock` in the library folder before sharing it.", source.display())))?;
        let lock = select(&original, ns)?;
        if kind.is_file() && lock != original {
            return Err(invalid(
                "archive includes files outside the requested library and its dependencies",
            ));
        }
        let (modules, store) = verify_locked_closure(
            &root,
            None,
            lock.modules.keys().cloned().collect(),
            &lock,
            &mut ParseCache::default(),
            &mut (1..STD_FILE_ID),
            None,
        )?;
        let paths: BTreeSet<_> = lock.modules.values().map(|m| root.join(&m.path)).collect();
        for ns in namespaces(&lock)? {
            let dir = root.join("vendor").join(ns);
            if let Some(extra) = plumb_files(&dir)?.difference(&paths).next() {
                return Err(LoaderError::UnpinnedModule(extra.clone()));
            }
        }
        Ok(Self {
            archive_sha256,
            lock,
            modules,
            store,
        })
    }

    fn info(self) -> Library {
        let modules = self
            .modules
            .iter()
            .map(|(name, source)| {
                let pin = &self.lock.modules[name];
                let description = source
                    .text
                    .lines()
                    .map(str::trim)
                    .take_while(|line| line.starts_with("--"))
                    .map(|line| line.trim_start_matches('-').trim())
                    .collect::<Vec<_>>()
                    .join(" ");
                let declarations = plumb_syntax::parser::parse(source)
                    .module
                    .items
                    .iter()
                    .filter_map(item_name)
                    .collect();
                (
                    name.clone(),
                    ModuleInfo {
                        path: pin.path.clone(),
                        sha256: pin.sha256.clone(),
                        imports: pin.imports.clone(),
                        description,
                        declarations,
                    },
                )
            })
            .collect();
        Library {
            archive_sha256: self.archive_sha256,
            modules,
            artifacts: self.lock.artifacts,
        }
    }

    fn files(&self) -> impl Iterator<Item = (&str, &[u8])> {
        self.modules
            .iter()
            .map(|(name, source)| {
                (
                    self.lock.modules[name].path.as_str(),
                    source.text.as_bytes(),
                )
            })
            .chain(self.lock.artifacts.values().map(|pin| {
                (
                    pin.path.as_str(),
                    self.store.bytes(&pin.sha256).expect("verified artifact"),
                )
            }))
    }
}

pub fn list(
    source: &Path,
    ns: Option<&str>,
    expected_sha256: Option<&str>,
) -> Result<Library, LoaderError> {
    if source == Path::new(".")
        && ns.is_none()
        && expected_sha256.is_none()
        && !source.join("vendor").exists()
        && source
            .join(WORKSPACE_LOCK)
            .symlink_metadata()
            .is_err_and(|e| e.kind() == io::ErrorKind::NotFound)
    {
        return Ok(Library {
            archive_sha256: None,
            modules: BTreeMap::new(),
            artifacts: BTreeMap::new(),
        });
    }
    Ok(Package::open(source, ns, expected_sha256)?.info())
}

pub fn pack(root: &Path, ns: &str, output: &Path) -> Result<Library, LoaderError> {
    let package = Package::open(root, Some(namespace(ns)?), None)?;
    let digest = archive::write(output, &package.lock, package.files())?;
    let mut report = package.info();
    report.archive_sha256 = Some(digest);
    Ok(report)
}

fn namespaces(lock: &Lockfile) -> Result<BTreeSet<&str>, LoaderError> {
    lock.modules.keys().map(|m| owner(m)).collect()
}

// The same bytes can have different revision counters in two authors' workspaces.
fn same_contents(a: &Lockfile, b: &Lockfile) -> bool {
    a.artifacts == b.artifacts
        && a.modules.len() == b.modules.len()
        && a.modules.iter().all(|(name, pin)| {
            b.modules.get(name).is_some_and(|other| {
                pin.path == other.path
                    && pin.sha256 == other.sha256
                    && pin.byte_length == other.byte_length
            })
        })
}

fn check_directory(path: &Path) -> Result<bool, LoaderError> {
    match path.symlink_metadata() {
        Ok(meta) if meta.is_dir() && io_at(path, path.canonicalize())? == path => Ok(true),
        Ok(_) => Err(LoaderError::InvalidPath(path.to_owned())),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(false),
        Err(source) => Err(LoaderError::Io {
            path: path.into(),
            source,
        }),
    }
}

pub fn add(
    root: &Path,
    ns: &str,
    source: &Path,
    expected_sha256: Option<&str>,
) -> Result<Library, LoaderError> {
    let root = canonical_root(root)?;
    user_workspace(&root)?;
    let package = Package::open(source, Some(namespace(ns)?), expected_sha256)?;
    #[cfg(unix)]
    let _guard = workspace_guard(&root)?;
    let mut lock = load_existing_lockfile(&root, WORKSPACE_LOCK)?
        .map(|(lock, _)| lock)
        .unwrap_or_else(empty);
    check_dependencies(&lock)?;
    let vendor = root.join("vendor");
    let existed = check_directory(&vendor)?;
    if !vendor
        .join(WORKSPACE_LOCK)
        .symlink_metadata()
        .is_err_and(|e| e.kind() == io::ErrorKind::NotFound)
    {
        return Err(invalid(
            "vendor/ is a separate workspace. Install from its parent without a nested plumb.lock.",
        ));
    }
    let mut fresh = BTreeSet::new();
    for name in namespaces(&package.lock)? {
        let dir = vendor.join(name);
        let prefix = format!("vendor.{name}.");
        let installed = lock.modules.keys().any(|m| m.starts_with(&prefix));
        if installed {
            let existing = Package::open(&root, Some(name), None)?;
            if !same_contents(&existing.lock, &select(&package.lock, Some(name))?) {
                return Err(invalid(format!(
                    "namespace `{name}` is already pinned to different contents. Restore the matching dependency or use a separate workspace."
                )));
            }
        } else if check_directory(&dir)? {
            return Err(invalid(format!(
                "refusing to overwrite existing folder `{}`",
                dir.display()
            )));
        } else {
            fresh.insert(name);
        }
    }
    if fresh.is_empty() {
        return Ok(package.info());
    }
    let staging = staging(&root)?;
    for (path, bytes) in package.files() {
        if fresh.contains(path_owner(path)?) {
            let dest = staging.path().join(path);
            io_at(
                &dest,
                fs::create_dir_all(dest.parent().expect("library subtree")),
            )?;
            io_at(&dest, fs::write(&dest, bytes))?;
        }
    }
    for (name, pin) in &package.lock.modules {
        if fresh.contains(owner(name)?) {
            lock.modules.insert(name.clone(), pin.clone());
        }
    }
    for (key, pin) in &package.lock.artifacts {
        if fresh.contains(path_owner(key)?)
            && lock.artifacts.insert(key.clone(), pin.clone()).is_some()
        {
            return Err(invalid(format!(
                "refusing to replace existing data pin `{key}`"
            )));
        }
    }
    if !existed {
        io_at(&vendor, fs::create_dir(&vendor))?;
    }
    let mut installed = Vec::new();
    let result = (|| {
        for name in fresh {
            let dir = vendor.join(name);
            io_at(
                &dir,
                fs::rename(staging.path().join("vendor").join(name), &dir),
            )?;
            installed.push(dir);
        }
        persist_lock(&root, WORKSPACE_LOCK, &lock)
    })();
    if let Err(error) = result {
        for dir in installed {
            let _ = fs::remove_dir_all(dir);
        }
        if !existed {
            let _ = fs::remove_dir(&vendor);
        }
        return Err(error);
    }
    Ok(package.info())
}
