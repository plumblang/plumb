//! A library is an ordinary locked subtree, with the same module and data paths everywhere.
use super::*;
use plumb_syntax::diag::Severity;
use plumb_syntax::parser::Parse;

mod archive;
mod package;
pub use package::{Library, ModuleInfo, add, list, pack};

fn invalid(detail: impl Into<String>) -> LoaderError {
    LoaderError::Library(detail.into())
}

fn user_workspace(root: &Path) -> Result<(), LoaderError> {
    if root
        .ancestors()
        .any(|dir| dir.ends_with("std") && (dir == root || dir.join(STD_LOCK).is_file()))
    {
        return Err(invalid(
            "install and review libraries in a user workspace outside std/",
        ));
    }
    Ok(())
}

fn staging(parent: &Path) -> Result<tempfile::TempDir, LoaderError> {
    let mut builder = tempfile::Builder::new();
    builder.prefix(".plumb-library-");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        builder.permissions(fs::Permissions::from_mode(0o700));
    }
    io_at(parent, builder.tempdir_in(parent))
}

pub(super) fn is_vendor(name: &str) -> bool {
    name.split('.')
        .next()
        .is_some_and(|s| s.eq_ignore_ascii_case("vendor"))
}

fn namespace(name: &str) -> Result<&str, LoaderError> {
    if !valid_identifier(name)
        || name.bytes().any(|b| b.is_ascii_uppercase())
        || matches!(name, "std" | "target")
        || !portable(name)
    {
        return Err(invalid(format!(
            "invalid namespace `{name}`. Use one lowercase identifier other than `std`, e.g. `clocks`."
        )));
    }
    Ok(name)
}

fn portable(part: &str) -> bool {
    let base = part.split('.').next().unwrap_or_default();
    !base.is_empty()
        && !part.ends_with('.')
        && part.bytes().all(|b| {
            b.is_ascii_lowercase() || b.is_ascii_digit() || matches!(b, b'_' | b'-' | b'.')
        })
        && !matches!(base, "con" | "prn" | "aux" | "nul")
        && !(base.len() == 4
            && (base.starts_with("com") || base.starts_with("lpt"))
            && base.as_bytes()[3].is_ascii_digit())
}

fn owner(module: &str) -> Result<&str, LoaderError> {
    let mut parts = module.splitn(3, '.');
    if let (Some("vendor"), Some(name), Some(_)) = (parts.next(), parts.next(), parts.next()) {
        return namespace(name);
    }
    Err(invalid(format!(
        "expected `vendor.<namespace>.<module>`, found `{module}`"
    )))
}

fn path_owner(path: &str) -> Result<&str, LoaderError> {
    validate_relative(path)?;
    if let Some((name, rest)) = path.strip_prefix("vendor/").and_then(|s| s.split_once('/'))
        && rest
            .split('/')
            .all(|part| portable(part) && part != "target")
        && matches!(
            rest.rsplit_once('.'),
            Some((_, "plumb" | "json" | "csv" | "fits"))
        )
    {
        return namespace(name);
    }
    Err(invalid(format!(
        "invalid library path `{path}`. Use portable lowercase .plumb, .json, .csv or .fits files under vendor/<namespace>/."
    )))
}

pub(super) fn check_source(name: &str, parsed: &Parse) -> Result<(), LoaderError> {
    let ns = owner(name)?;
    path_owner(&format!("{}.plumb", name.replace('.', "/")))?;
    if !parsed.module.holes.is_empty() {
        return Err(invalid(format!(
            "cannot package `{name}` with unfilled expressions (P0304)"
        )));
    }
    if let Some(error) = parsed
        .diagnostics
        .iter()
        .find(|d| d.severity == Severity::Error)
    {
        return Err(invalid(format!(
            "cannot package `{name}`: {}",
            error.message
        )));
    }
    for import in source_imports(&parsed.module) {
        if !is_std_module(&import) && !is_vendor(&import) {
            return Err(invalid(format!(
                "`{name}` imports workspace module `{import}`. Use another pinned vendor library or std."
            )));
        }
    }
    for item in &parsed.module.items {
        match &item.kind {
            ItemKind::Scope { .. } | ItemKind::Audit { .. } => {
                return Err(invalid(format!(
                    "`{name}` cannot define a scope or select an audit. Review the library and write a separate local referee outside vendor/."
                )));
            }
            ItemKind::Claim {
                method: Some(method),
                ..
            } if method.name.text == "lean" => {
                return Err(invalid(format!(
                    "`{name}` cannot load Lean sidecars or Lake projects. Libraries contain only Plumb modules and numeric data."
                )));
            }
            ItemKind::Artifact { pins, .. } => {
                for pin in pins {
                    if let Some(file) = pin.node.supplied_file()
                        && (matches!(pin.node, Pin::Producer(_))
                            || path_owner(&file.path)? != ns
                            || file.path.ends_with(".plumb"))
                    {
                        return Err(invalid(format!(
                            "`{name}` may pin a producer by digest and supply only raw inputs under vendor/{ns}/"
                        )));
                    }
                    if let Pin::From(path) = &pin.node
                        && (path_owner(&path.value)? != ns || path.value.ends_with(".plumb"))
                    {
                        return Err(invalid(format!(
                            "`{name}` must keep its raw data under vendor/{ns}/. Found `{}`.",
                            path.value
                        )));
                    }
                }
            }
            _ => {}
        }
    }
    Ok(())
}

pub(super) fn check_pins(
    name: &str,
    file: &SourceFile,
    pin: &LockedModule,
    lock: &Lockfile,
    parses: &mut ParseCache,
) -> Result<(), LoaderError> {
    if is_vendor(name) {
        let parsed = parses.get(file);
        check_source(name, &parsed)?;
        if !source_imports(&parsed.module).eq(pin.imports.iter().cloned())
            || pin
                .artifacts
                .iter()
                .any(|key| lock.artifacts.get(key).is_none_or(|a| a.path != *key))
        {
            return Err(invalid(format!(
                "imports or data pins for `{name}` differ from its source"
            )));
        }
    } else if !is_std_module(name)
        && file.text.contains("vendor")
        && !source_imports(&parses.get(file).module)
            .filter(|s| is_vendor(s))
            .eq(pin.imports.iter().filter(|s| is_vendor(s)).cloned())
    {
        // Adding a package must not satisfy a previously unrecorded import of a locked referee.
        return Err(invalid(format!(
            "unrecorded library import in `{name}`. Review and lock the dependency before using it."
        )));
    }
    Ok(())
}

pub(super) fn check_artifacts<'a>(
    name: &str,
    paths: impl IntoIterator<Item = &'a String>,
) -> Result<(), LoaderError> {
    if !is_vendor(name)
        && !is_std_module(name)
        && let Some(path) = paths.into_iter().find(|p| {
            p.split('/')
                .next()
                .is_some_and(|s| s.eq_ignore_ascii_case("vendor"))
        })
    {
        return Err(invalid(format!(
            "`{name}` cannot take data directly from `{path}`. Import the library module that owns the data."
        )));
    }
    Ok(())
}

pub(super) fn check_dependencies(lock: &Lockfile) -> Result<(), LoaderError> {
    for (name, pin) in &lock.modules {
        for import in &pin.imports {
            if is_vendor(import) && !lock.modules.contains_key(import) {
                let ns = owner(import)?;
                return Err(invalid(format!(
                    "`{name}` needs missing library module `{import}`. Run `plumb library add {ns} <folder-or-tar>`."
                )));
            }
        }
        check_artifacts(name, &pin.artifacts)?;
    }
    Ok(())
}

pub(super) fn require_review(
    previous: Option<&Lockfile>,
    next: &Lockfile,
    referees: BTreeSet<String>,
) -> Result<(), LoaderError> {
    let unchanged = |name: &str, pin: &LockedModule| {
        previous.is_some_and(|old| {
            old.modules.get(name) == Some(pin)
                && pin
                    .artifacts
                    .iter()
                    .all(|key| old.artifacts.get(key) == next.artifacts.get(key))
        })
    };
    if let Some(old) = previous {
        let mut pinned = BTreeSet::new();
        for name in old.modules.keys().filter(|name| is_vendor(name)) {
            pinned.insert(owner(name)?);
            if !next.modules.contains_key(name) {
                return Err(invalid(format!(
                    "locked library module `{name}` was removed. Restore it or review the removal with `plumb lock --review-libraries`."
                )));
            }
        }
        for (name, pin) in &next.modules {
            if is_vendor(name) && pinned.contains(owner(name)?) && !unchanged(name, pin) {
                return Err(invalid(format!(
                    "locked library `{name}` changed. Restore the pinned files or review the changes before running `plumb lock --review-libraries`."
                )));
            }
        }
    }
    if !next.modules.keys().any(|name| is_vendor(name)) {
        return Ok(());
    }
    for referee in referees {
        let mut pending = BTreeSet::from([referee.as_str()]);
        let mut seen = BTreeSet::new();
        let mut dependency = None;
        let mut changed = false;
        while let Some(name) = pending.pop_first() {
            if !seen.insert(name) {
                continue;
            }
            if is_vendor(name) {
                dependency = Some(name);
            }
            if let Some(pin) = next.modules.get(name) {
                changed |= !unchanged(name, pin);
                pending.extend(pin.imports.iter().map(String::as_str));
            }
        }
        if changed && let Some(name) = dependency {
            return Err(invalid(format!(
                "referee `{referee}` depends on `{name}`. Review its imports, data, assumptions and budgets, then run `plumb lock --review-libraries` to admit the local referee."
            )));
        }
    }
    Ok(())
}

pub fn lock_reviewed(path: &Path) -> Result<(PathBuf, Lockfile), LoaderError> {
    lock_reviewed_with_parses(path, ParseCache::default())
}

pub fn lock_reviewed_with_parses(
    path: &Path,
    parses: ParseCache,
) -> Result<(PathBuf, Lockfile), LoaderError> {
    let root = if path.is_file() {
        find_workspace_root_for_file(path)?
    } else {
        canonical_root(path)?
    };
    user_workspace(&root)?;
    let lock = prepare_lock(&root, WORKSPACE_LOCK, None, LockAction::Review, parses)?;
    Ok((root.join(WORKSPACE_LOCK), lock))
}

/// Live edits are allowed in the candidate, never in the dependency it imports.
#[derive(Default)]
pub(super) struct Live {
    lock: Option<Lockfile>,
    artifacts: BTreeSet<String>,
}

impl Live {
    pub(super) fn source(
        &mut self,
        root: &Path,
        name: &str,
        kinds: &mut BTreeMap<String, ArtifactFormats>,
        parses: &mut ParseCache,
    ) -> Result<SourceFile, LoaderError> {
        let ns = owner(name)?;
        if self.lock.is_none() {
            self.lock = load_existing_lockfile(root, WORKSPACE_LOCK)?.map(|(lock, _)| lock);
        }
        let (lock, pin) = self.lock.as_ref()
            .and_then(|lock| Some((lock, lock.modules.get(name)?)))
            .ok_or_else(|| invalid(format!(
                "missing pin for `{name}`. Restore plumb.lock or run `plumb library add {ns} <folder-or-tar>`."
            )))?;
        verify_workspace_module_pin(root, name, pin)?;
        let (_, source) = verify_module_pin(root, pin, FileId(0))?;
        let artifacts = verify_module_refs(root, name, &source, lock, kinds, parses)?;
        self.artifacts.extend(artifacts);
        Ok(source)
    }

    pub(super) fn load_artifacts(
        &self,
        root: &Path,
        kinds: &BTreeMap<String, ArtifactFormats>,
        store: &mut MemoryStore,
        memo: Option<&mut ArtifactMemo>,
    ) -> Result<(), LoaderError> {
        if let Some(lock) = &self.lock {
            load_artifact_pins(
                root,
                self.artifacts.iter().map(|key| &lock.artifacts[key]),
                kinds,
                None,
                false,
                store,
                memo,
            )?;
        }
        Ok(())
    }
}
