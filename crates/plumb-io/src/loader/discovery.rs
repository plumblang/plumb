//! Read declarations and axis roles only. Never load a value table, proof or solver.
use super::*;
use plumb_check::discover::Sources;
use plumb_syntax::diag::Severity;

pub(super) fn axis_roles(path: &Path, bytes: &[u8]) -> Result<BTreeSet<String>, LoaderError> {
    let axes: AxesArtifact = parse_json_strict(bytes, &path.to_string_lossy())?;
    if axes.schema_version != "plumb.axis_manifest/v1" {
        return Err(LoaderError::InvalidDataArtifact {
            path: path.into(),
            detail: "expected an axis manifest".into(),
        });
    }
    Ok(axes.items.into_iter().filter_map(|i| i.role).collect())
}

pub fn read(
    target: Option<&Path>,
    std_root: Option<&Path>,
    include_workspace: bool,
) -> Result<Sources, LoaderError> {
    let mut sources = Sources::default();
    let mut parses = ParseCache::default();
    let std_root = std_root.map(canonical_root).transpose()?;
    let (std, digest, files) = if let Some(dir) = &std_root {
        let (lock, digest) = load_existing_lockfile(dir, STD_LOCK)?
            .ok_or_else(|| LoaderError::MissingStdLock(dir.join(STD_LOCK)))?;
        let mut files = BTreeMap::new();
        let mut ids = STD_FILE_ID..=u32::MAX;
        for (name, pin) in &lock.modules {
            if !is_std_module(name)
                || module_path_to_rel_file(name, Some("std"))? != Path::new(&pin.path)
            {
                return Err(LoaderError::InvalidPath(dir.join(&pin.path)));
            }
            let (_, mut file) = verify_module_pin(
                dir,
                pin,
                FileId(ids.next().ok_or(LoaderError::TooManyModules)?),
            )?;
            file.name = format!("std/{}", pin.path);
            files.insert(name.clone(), file.verified_as(name.clone()));
        }
        parses.select_core(files.get("std.core"));
        (lock, digest, files)
    } else {
        (
            verify_embedded_std_lock()?,
            embedded_std_lock_sha256().to_owned(),
            std_modules(),
        )
    };
    sources.std_lock_sha256 = digest;
    for (name, source) in files {
        let parsed = parses.get(&source);
        if let Some(import) = source_imports(&parsed.module).find(|import| !is_std_module(import)) {
            return Err(LoaderError::StdWorkspaceImport {
                module: name,
                import,
            });
        }
        add(
            &mut sources,
            name,
            source,
            &parsed,
            std_root.as_deref(),
            Some(&std),
        )?;
    }
    let Some(target) = target else {
        if include_workspace {
            return Err(LoaderError::Library(
                "a workspace search needs an entry file".into(),
            ));
        }
        return Ok(sources);
    };
    let path = io_at(target, target.canonicalize())?;
    let root = find_workspace_root_for_file(&path)?;
    let relative = path
        .strip_prefix(&root)
        .map_err(|_| LoaderError::InvalidPath(path.clone()))?;
    let entry = relative
        .with_extension("")
        .to_string_lossy()
        .replace(MAIN_SEPARATOR, ".");
    reject_std_workspace_module(&entry, relative)?;
    let workspace = load_existing_lockfile(&root, WORKSPACE_LOCK)?;
    if include_workspace && workspace.is_none() {
        return Err(LoaderError::MissingWorkspaceLock(root.join(WORKSPACE_LOCK)));
    }
    let entry = if module_path_to_rel_file(&entry, None).is_ok_and(|p| p == relative) {
        entry
    } else {
        "<entry>".to_owned()
    };
    sources.entry = entry.clone();
    let mut pending = BTreeSet::from([entry.clone()]);
    if let Some((lock, _)) = &workspace {
        pending.extend(
            lock.modules
                .keys()
                .filter(|m| library::is_vendor(m) || include_workspace)
                .cloned(),
        );
    }
    let mut ids = 1..STD_FILE_ID;
    while let Some(name) = pending.pop_first() {
        if sources.modules.contains_key(&name) {
            continue;
        }
        if is_std_module(&name) {
            return Err(LoaderError::UnknownStdImport {
                name,
                help: String::new(),
            });
        }
        let rel = if name == entry {
            relative.to_owned()
        } else {
            module_path_to_rel_file(&name, None)?
        };
        reject_std_workspace_module(&name, &rel)?;
        let id = if name == entry {
            FileId(0)
        } else {
            FileId(ids.next().ok_or(LoaderError::TooManyModules)?)
        };
        let pinned = library::is_vendor(&name) || include_workspace && name != entry;
        let lock = workspace.as_ref().map(|(l, _)| l).filter(|_| pinned);
        let mut source = if pinned {
            let (l, pin) = lock
                .and_then(|l| Some((l, l.modules.get(&name)?)))
                .ok_or_else(|| LoaderError::UnpinnedModule(root.join(&rel)))?;
            verify_workspace_module_pin(&root, &name, pin)?;
            let (_, file) = verify_module_pin(&root, pin, id)?;
            library::check_pins(&name, &file, pin, l, &mut parses)?;
            file
        } else {
            let file = rooted_file(&root, &rel)?;
            source_file(&file, io_at(&file, fs::read(&file))?)?
        };
        source.id = id;
        source.name = rel.to_string_lossy().into_owned();
        let parsed = parses.get(&source);
        pending.extend(source_imports(&parsed.module));
        add(&mut sources, name, source, &parsed, Some(&root), lock)?;
    }
    Ok(sources)
}

fn add(
    sources: &mut Sources,
    module: String,
    file: SourceFile,
    parsed: &Parse,
    root: Option<&Path>,
    lock: Option<&Lockfile>,
) -> Result<(), LoaderError> {
    if let Some(error) = parsed
        .diagnostics
        .iter()
        .find(|d| d.severity == Severity::Error)
    {
        let (line, _) = file.line_col(error.primary.span.start);
        return Err(LoaderError::Library(format!(
            "{}:{line}: {} {}",
            file.name,
            error.code.as_str(),
            error.message
        )));
    }
    for item in &parsed.module.items {
        let ItemKind::Artifact {
            name,
            ty: Type::Named { name: kind, .. },
            pins,
        } = &item.kind
        else {
            continue;
        };
        if kind.text != "Axes" {
            continue;
        }
        let Some(path) = pins.iter().find_map(|pin| match &pin.node {
            Pin::From(p) => Some(&p.value),
            _ => None,
        }) else {
            continue;
        };
        validate_relative(path)?;
        let pin = lock
            .map(|l| {
                l.artifacts
                    .get(path)
                    .filter(|p| p.path == *path)
                    .ok_or_else(|| LoaderError::UnpinnedArtifact {
                        module: module.clone(),
                        artifact: path.clone(),
                    })
            })
            .transpose()?;
        let (roles, digest) = if let Some(root) = root {
            let file = locked_file(root, path)?;
            let bytes = io_at(&file, fs::read(&file))?;
            if let Some(pin) = pin
                && let Some(actual) = pin_mismatch(&bytes, &pin.sha256, pin.byte_length)
            {
                return Err(LoaderError::ArtifactHashMismatch {
                    path: file,
                    expected: pin_label(&pin.sha256, pin.byte_length),
                    actual,
                });
            }
            let roles = axis_roles(&file, &bytes)?;
            if let Some(index) = pin.and_then(|p| p.axis_roles.as_ref())
                && !roles.iter().eq(index)
            {
                return Err(LoaderError::InvalidDataArtifact {
                    path: file,
                    detail: "pinned role index differs from axis manifest".into(),
                });
            }
            (roles, sha256_hex(&bytes))
        } else {
            let pin = pin.expect("embedded lock");
            let roles = pin.axis_roles.as_ref().ok_or_else(|| {
                LoaderError::EmbeddedStdLock(format!("missing axis role index for {path}"))
            })?;
            (roles.iter().cloned().collect(), pin.sha256.clone())
        };
        sources
            .axes
            .insert((module.clone(), name.text.clone()), (roles, digest));
    }
    sources
        .modules
        .insert(module.clone(), parsed.module.clone());
    sources.files.insert(module, file);
    Ok(())
}
