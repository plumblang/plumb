use super::analysis::{Document, EditorDiagnostic, analyze, contains};
use super::protocol::{Position, Range};
use super::symbols::{Symbol, assumption_help, find_symbol, markdown_code, word_at};
use crate::loader::{
    STD_LOCK, WORKSPACE_LOCK, declares_scope, load_embedded_std_artifacts_for,
    load_existing_lockfile, locked_file, module_path_to_rel_file, pin_embedded_std_artifacts,
};
use crate::runner::doc::Dimension;
use plumb_check::{MemoryStore, ParseCache};
use plumb_domain::ArtifactStore;
use plumb_evaluate::CheckerRegistry;
use plumb_stdlib::{STD_ARTIFACT_PREFIX, STD_FILE_ID_BASE, is_std_module};
use plumb_syntax::ast::{ItemKind, Member, Pin};
use plumb_syntax::ir::ResolvedProgram;
use plumb_syntax::parser::{UnitSymbols, expr_text};
use plumb_syntax::resolve::is_prelude_symbol;
use plumb_syntax::resolve::{std_modules, std_units};
use plumb_syntax::span::{FileId, SourceFile, Span};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::{
    fs, io,
    path::{Path, PathBuf},
    sync::Arc,
};
use tempfile::TempDir;

pub(super) struct Workspace {
    pub roots: Vec<PathBuf>,
    pub buffers: BTreeMap<String, Buffer>,
    paths: BTreeMap<PathBuf, String>,
    embedded: Embedded,
    cache: Option<TempDir>,
    checkers: CheckerRegistry,
}

pub(super) struct Buffer {
    path: Option<PathBuf>,
    pub doc: Arc<Document>,
    pub version: i32,
    pub snapshot: Option<Snapshot>,
}

struct Embedded {
    docs: BTreeMap<String, Arc<Document>>,
    artifacts: MemoryStore,
}

struct Dependency {
    doc: Arc<Document>,
    location: FileLocation,
    imported_at: Option<Span>,
}

#[derive(Clone)]
enum FileLocation {
    Local(PathBuf),
    Embedded,
}

pub(super) struct Snapshot {
    symbols: UnitSymbols,
    dependencies: BTreeMap<String, Dependency>,
    resolved: ResolvedProgram,
    pub diagnostics: Vec<EditorDiagnostic>,
}

enum Target<'a> {
    Entry(&'a Symbol),
    Module(&'a Dependency, Option<&'a Symbol>),
}

impl Target<'_> {
    fn markdown(&self, p: &ResolvedProgram, checkers: &CheckerRegistry) -> String {
        let symbol = match self {
            Self::Entry(symbol) | Self::Module(_, Some(symbol)) => symbol,
            Self::Module(dep, None) => return format!("Plumb module `{}`", dep.doc.source.name),
        };
        let method = match symbol.detail() {
            "claim" => p
                .claims
                .values()
                .find(|c| c.name_span == symbol.selection)
                .map(|c| &c.method),
            "compare" => p
                .compares
                .values()
                .find(|c| c.name_span == symbol.selection)
                .map(|c| &c.method),
            _ => None,
        };
        if let Some(checker) = method.and_then(|m| checkers.get(&m.name.text)) {
            return markdown_code(&format!(
                "{} {} by {}",
                symbol.detail(),
                symbol.name,
                checker.id
            ));
        }
        symbol.markdown()
    }
}

#[derive(Serialize)]
pub(super) struct Location {
    uri: String,
    range: Range,
}

impl Workspace {
    pub fn new() -> io::Result<Self> {
        let sources = std_modules();
        let mut artifacts = MemoryStore::default();
        let mut parses = ParseCache::default();
        pin_embedded_std_artifacts(&mut artifacts).map_err(io::Error::other)?;
        let docs = sources
            .into_iter()
            .map(|(name, source)| {
                let parsed = parses.get(&source);
                (name, Arc::new(Document::new(source, Some(parsed))))
            })
            .collect();
        Ok(Self {
            roots: Vec::new(),
            buffers: BTreeMap::new(),
            paths: BTreeMap::new(),
            embedded: Embedded { docs, artifacts },
            cache: None,
            checkers: CheckerRegistry::builtin(),
        })
    }

    pub fn open(&mut self, uri: String, version: i32, text: String) {
        let path = uri_path(&uri).map(|path| normalize_path(&path));
        if self
            .buffers
            .get(&uri)
            .is_some_and(|buffer| buffer.path != path)
        {
            self.close(&uri);
        }
        let name = path
            .as_ref()
            .map_or_else(|| uri.clone(), |path| path.to_string_lossy().into_owned());
        let doc = Arc::new(Document::new(SourceFile::new(name, text), None));
        if let Some(path) = &path {
            self.paths.insert(path.clone(), uri.clone());
        }
        self.buffers.insert(
            uri,
            Buffer {
                path,
                doc,
                version,
                snapshot: None,
            },
        );
    }

    pub fn close(&mut self, uri: &str) -> bool {
        let Some(buffer) = self.buffers.remove(uri) else {
            return false;
        };
        if let Some(path) = &buffer.path
            && self.paths.get(path).is_some_and(|mapped| mapped == uri)
        {
            self.paths.remove(path);
            if let Some((other_uri, _)) = self
                .buffers
                .iter()
                .find(|(_, buffer)| buffer.path.as_ref() == Some(path))
            {
                self.paths.insert(path.clone(), other_uri.clone());
            }
        }
        true
    }

    pub fn refresh(&mut self) {
        for uri in self.buffers.keys().cloned().collect::<Vec<_>>() {
            let (doc, snapshot) = self.snapshot(&self.buffers[&uri]);
            let buffer = self.buffers.get_mut(&uri).unwrap();
            buffer.doc = doc;
            buffer.snapshot = Some(snapshot);
        }
    }

    fn snapshot(&self, buffer: &Buffer) -> (Arc<Document>, Snapshot) {
        let path = buffer.path.as_deref();
        let root = self.workspace_root(path);
        // The definition cache only materializes individual embedded files.
        let embedded_entry = path.and_then(|path| {
            let cache = self.cache.as_ref()?;
            std_entry(path, &normalize_path(&cache.path().join("std")))
        });
        let std_root = if embedded_entry.is_some() {
            None
        } else {
            self.std_root(path)
        };
        let core = std_root.as_deref().and_then(|root| {
            let path = self.import_file(root, Path::new("core.plumb"))?;
            self.read_source(FileId(0), &path, "std/core.plumb".into())
        });
        let symbols = UnitSymbols::for_core(core.as_ref());
        let unchanged = buffer
            .snapshot
            .as_ref()
            .map_or_else(|| symbols.is_embedded(), |s| s.symbols == symbols);
        let doc = if unchanged {
            buffer.doc.clone()
        } else {
            let parsed = symbols.parse(&buffer.doc.source);
            Arc::new(Document::new(
                buffer.doc.source.clone(),
                Some(Arc::new(parsed)),
            ))
        };
        let std_entry = embedded_entry.or_else(|| std_entry(path?, std_root.as_deref()?));
        let std_name = std_entry.as_ref().map(|(name, _)| name);
        let std_doc = std_entry.as_ref().map(|(module, name)| {
            let mut source = doc.source.clone().verified_as(module.clone());
            source.name.clone_from(name);
            Document::new(source, Some(doc.parsed.clone()))
        });
        let entry = std_doc.as_ref().unwrap_or(&doc);
        let mut pending = BTreeMap::from([("std.core".into(), None)]);
        pending.extend(
            entry
                .module()
                .imports
                .iter()
                .map(|import| (import.path.dotted(), Some(import.path.span))),
        );
        if let Some(target) = plumb_check::authoring_scope(std::slice::from_ref(entry.module())) {
            let scope = target.dotted();
            let mut owners = if let Some(dir) = &std_root {
                self.scope_owners(dir, STD_LOCK, &scope, path)
            } else {
                self.embedded
                    .docs
                    .iter()
                    .filter(|(_, doc)| declares_scope(doc.module(), &scope))
                    .map(|(name, _)| name.clone())
                    .collect()
            };
            if owners.is_empty()
                && let Some(root) = &root
            {
                owners = self.scope_owners(root, WORKSPACE_LOCK, &scope, path);
            }
            for name in owners {
                pending.entry(name).or_insert(Some(target.span));
            }
        }
        let mut visited = BTreeSet::new();
        let mut dependencies = BTreeMap::new();
        while let Some((name, imported_at)) = pending.pop_first() {
            if !visited.insert(name.clone()) || std_name == Some(&name) {
                continue;
            }
            let id = FileId(dependencies.len() as u32 + 1);
            let from_std = is_std_module(&name);
            let found = if from_std && std_root.is_none() {
                self.embedded
                    .docs
                    .get(&name)
                    .map(|doc| (doc.clone(), FileLocation::Embedded))
            } else {
                let import_root = if from_std { &std_root } else { &root };
                import_root.as_deref().and_then(|root| {
                    let relative =
                        module_path_to_rel_file(&name, from_std.then_some("std")).ok()?;
                    let path = self.import_file(root, &relative)?;
                    let doc = if buffer.path.as_ref() == Some(&path) {
                        doc.clone()
                    } else {
                        let relative = portable_path(&relative)?;
                        let name = if from_std {
                            format!("std/{relative}")
                        } else {
                            relative
                        };
                        let source = if name == "std/core.plumb" {
                            let mut source = core.clone()?;
                            source.id = id;
                            source
                        } else {
                            self.read_source(id, &path, name)?
                        };
                        let parsed = symbols.parse(&source);
                        Arc::new(Document::new(source, Some(Arc::new(parsed))))
                    };
                    Some((doc, FileLocation::Local(path)))
                })
            };
            if let Some((doc, location)) = found {
                for import in &doc.module().imports {
                    pending.entry(import.path.dotted()).or_insert(imported_at);
                }
                dependencies.insert(
                    name,
                    Dependency {
                        doc,
                        location,
                        imported_at,
                    },
                );
            }
        }

        let docs: BTreeMap<_, _> = dependencies
            .iter()
            .map(|(name, dep)| (name.clone(), dep.doc.clone()))
            .collect();
        let names = std_name.cloned().into_iter().collect();
        let mut store = LiveArtifacts {
            disk: MemoryStore::default(),
            embedded: std_root.is_none().then_some(&self.embedded.artifacts),
        };
        let incomplete = !entry.module().holes.is_empty()
            || docs.values().any(|doc| !doc.module().holes.is_empty());
        if !incomplete && std_root.is_none() {
            let embedded_modules: BTreeSet<String> = dependencies
                .iter()
                .filter(|(_, dep)| matches!(dep.location, FileLocation::Embedded))
                .map(|(name, _)| name.clone())
                .collect();
            if !embedded_modules.is_empty() {
                let _ = load_embedded_std_artifacts_for(&mut store.disk, &embedded_modules);
            }
        }
        if !incomplete {
            self.load_artifacts(
                root.as_deref(),
                std_root.as_deref(),
                entry,
                docs.values().map(Arc::as_ref),
                &mut store.disk,
            );
        }
        let (resolved, diagnostics) = analyze(entry, &names, &docs, &store);
        let diagnostics = diagnostics
            .iter()
            .filter_map(|diagnostic| {
                let span = diagnostic.primary.span;
                if span.file == entry.source.id {
                    return Some(EditorDiagnostic::new(
                        entry,
                        diagnostic,
                        span,
                        diagnostic.message.clone(),
                    ));
                }
                let (name, dep) = dependencies
                    .iter()
                    .find(|(_, dep)| dep.doc.source.id == span.file)?;
                let imported_at = dep.imported_at?;
                let position = dep.doc.range(span).start;
                Some(EditorDiagnostic::new(
                    entry,
                    diagnostic,
                    imported_at,
                    format!(
                        "{} (in {name} at {}:{})",
                        diagnostic.message,
                        position.line + 1,
                        position.character + 1
                    ),
                ))
            })
            .collect();
        (
            doc,
            Snapshot {
                symbols,
                dependencies,
                resolved,
                diagnostics,
            },
        )
    }

    fn workspace_root(&self, path: Option<&Path>) -> Option<PathBuf> {
        let Some(path) = path else {
            return self.roots.first().cloned();
        };
        let parent = path.parent()?;
        Some(
            parent
                .ancestors()
                .find(|dir| dir.join("plumb.lock").is_file())
                .unwrap_or(parent)
                .to_owned(),
        )
    }

    fn std_root(&self, path: Option<&Path>) -> Option<PathBuf> {
        match path {
            Some(path) => path.parent()?.ancestors().find_map(local_std),
            None => self
                .roots
                .iter()
                .flat_map(|root| root.ancestors())
                .find_map(local_std),
        }
    }

    fn scope_owners(
        &self,
        root: &Path,
        lock: &str,
        scope: &str,
        entry: Option<&Path>,
    ) -> Vec<String> {
        let Ok(Some((index, _))) = load_existing_lockfile(root, lock) else {
            return Vec::new();
        };
        index
            .modules
            .into_keys()
            .filter(|name| {
                let Ok(relative) =
                    module_path_to_rel_file(name, (lock == STD_LOCK).then_some("std"))
                else {
                    return false;
                };
                let Some(path) = self.import_file(root, &relative) else {
                    return false;
                };
                if Some(path.as_path()) == entry {
                    return false;
                }
                if let Some(uri) = self.paths.get(&path) {
                    return declares_scope(self.buffers[uri].doc.module(), scope);
                }
                let Ok(text) = fs::read_to_string(&path) else {
                    return false;
                };
                text.contains("scope")
                    && text.contains(scope)
                    && declares_scope(
                        &plumb_syntax::parser::parse(&SourceFile::new(name, text)).module,
                        scope,
                    )
            })
            .collect()
    }

    fn import_file(&self, root: &Path, relative: &Path) -> Option<PathBuf> {
        let path = root.join(relative);
        if self.paths.contains_key(&path) {
            Some(path)
        } else {
            locked_file(root, &portable_path(relative)?).ok()
        }
    }

    fn read_source(&self, id: FileId, path: &Path, name: String) -> Option<SourceFile> {
        let text = if let Some(uri) = self.paths.get(path) {
            self.buffers[uri].doc.source.text.clone()
        } else {
            fs::read_to_string(path).ok()?
        };
        Some(SourceFile::with_id(id, name, text))
    }

    fn load_artifacts<'a>(
        &self,
        root: Option<&Path>,
        std_root: Option<&Path>,
        entry: &'a Document,
        imports: impl Iterator<Item = &'a Document>,
        store: &mut MemoryStore,
    ) {
        let mut seen = BTreeSet::new();
        for doc in std::iter::once(entry).chain(imports) {
            if doc.source.id.0 >= STD_FILE_ID_BASE {
                continue;
            }
            let from_std = doc.source.name.starts_with("std/");
            for item in &doc.module().items {
                let ItemKind::Artifact { pins, .. } = &item.kind else {
                    continue;
                };
                for path in pins.iter().filter_map(|pin| match &pin.node {
                    Pin::From(path) => Some(path.value.as_str()),
                    other => other.supplied_file().map(|file| file.path.as_str()),
                }) {
                    if !seen.insert((from_std, path)) {
                        continue;
                    }
                    let artifact = if from_std {
                        std_root.and_then(|root| locked_file(root, path).ok())
                    } else {
                        root.and_then(|root| locked_file(root, path).ok())
                    };
                    if let Some(file) = artifact
                        && let Ok(bytes) = fs::read(file)
                    {
                        let key = if from_std {
                            format!("{STD_ARTIFACT_PREFIX}{path}")
                        } else {
                            path.to_owned()
                        };
                        store.insert_hashed(key, bytes);
                    }
                }
            }
        }
    }

    pub fn hover(&self, uri: &str, position: Position) -> Option<(Range, String)> {
        let buffer = self.buffers.get(uri)?;
        let offset = buffer.doc.offset(position)?;
        if let Some(hover) = buffer
            .snapshot
            .as_ref()?
            .diagnostics
            .iter()
            .find_map(|d| d.hole_hover(&buffer.doc, offset))
        {
            return Some(hover);
        }
        let word = word_at(&buffer.doc, offset)?;
        let offset = offset.min(word.span.end.saturating_sub(1));
        let unit = || {
            if word.text == "1" {
                return Some(
                    "`1` — dimensionless unity\n\nPhysical dimension: Dimensionless.".into(),
                );
            }
            let unit = match &buffer.snapshot {
                Some(snapshot) => snapshot.resolved.units.get(&word.text).cloned(),
                None => std_units().remove(&word.text),
            }?;
            let scale = match &unit.scale {
                Some(scale) => format!(
                    "`{} = {}`. {}",
                    unit.symbol,
                    expr_text(scale, 0),
                    unit.authority
                ),
                None => format!("Base unit. {}", unit.authority),
            };
            Some(format!(
                "`{}` — {}\n\n{scale}\n\nPhysical dimension: {}.",
                unit.symbol,
                unit.name,
                Dimension::of(unit.dimension).label()
            ))
        };
        let method = || {
            self.checkers
                .get(&word.text)
                .filter(|_| word.method)
                .map(|checker| {
                    format!(
                        "{}\n\n{}",
                        markdown_code(&format!("by {}", checker.id)),
                        checker.summary
                    )
                })
        };
        let text = method()
            .or_else(|| word.unit.then(unit).flatten())
            .or_else(|| assumption_help(&word.text))
            .or_else(|| {
                let program = &buffer.snapshot.as_ref()?.resolved;
                buffer
                    .target(&word.text, offset)
                    .map(|target| target.markdown(program, &self.checkers))
            })
            .or_else(unit)
            .or_else(|| {
                is_prelude_symbol(&word.text)
                    .then(|| format!("`{}` — built-in Plumb symbol.", word.text))
            })?;
        Some((buffer.doc.range(word.span), text))
    }

    pub fn definition(&mut self, uri: &str, position: Position) -> Option<Location> {
        let buffer = self.buffers.get(uri)?;
        let offset = buffer.doc.offset(position)?;
        let word = word_at(&buffer.doc, offset)?;
        let offset = offset.min(word.span.end.saturating_sub(1));
        if word.method
            || (word.unit
                && buffer
                    .snapshot
                    .as_ref()
                    .is_some_and(|s| s.symbols.contains(&word.text)))
        {
            return None;
        }
        let (doc, location, span) = match buffer.target(&word.text, offset)? {
            Target::Entry(symbol) => {
                return Some(Location {
                    uri: uri.to_owned(),
                    range: buffer.doc.range(symbol.selection),
                });
            }
            Target::Module(dep, symbol) => {
                let span = symbol.map_or(Span::new(dep.doc.source.id, 0, 0), |s| s.selection);
                (dep.doc.clone(), dep.location.clone(), span)
            }
        };
        let path = match location {
            FileLocation::Local(path) => path,
            FileLocation::Embedded => self.materialize(&doc).ok()?,
        };
        Some(Location {
            uri: self.paths.get(&path).cloned().or_else(|| path_uri(&path))?,
            range: doc.range(span),
        })
    }

    fn materialize(&mut self, doc: &Document) -> io::Result<PathBuf> {
        if self.cache.is_none() {
            self.cache = Some(
                tempfile::Builder::new()
                    .prefix("plumb-lsp-std-")
                    .tempdir()?,
            );
        }
        let path = self.cache.as_ref().unwrap().path().join(&doc.source.name);
        if !path.exists() {
            fs::create_dir_all(path.parent().unwrap())?;
            let mut file = tempfile::NamedTempFile::new_in(path.parent().unwrap())?;
            io::Write::write_all(&mut file, doc.source.text.as_bytes())?;
            let mut permissions = file.as_file().metadata()?.permissions();
            permissions.set_readonly(true);
            file.as_file().set_permissions(permissions)?;
            file.persist(&path)?;
        }
        Ok(path)
    }
}

impl Buffer {
    fn target(&self, name: &str, offset: u32) -> Option<Target<'_>> {
        let doc = &self.doc;
        let snapshot = self.snapshot.as_ref()?;
        for import in &doc.module().imports {
            if !contains(import.span, offset) {
                continue;
            }
            let dep = snapshot.dependencies.get(&import.path.dotted())?;
            if contains(import.path.span, offset) {
                return Some(Target::Module(dep, None));
            }
            let selection = import
                .items
                .iter()
                .find(|item| contains(item.span, offset))?;
            return Some(Target::Module(
                dep,
                Some(find_symbol(&dep.doc, &selection.name.text)?),
            ));
        }

        let has_reference = |paths: &[plumb_syntax::ast::Path]| {
            paths.iter().any(|path| contains(path.span, offset))
        };
        let prediction_grant = |kind: &ItemKind| {
            matches!(kind, ItemKind::Predict { grants: Some(grants), .. }
                if has_reference(&grants.node))
        };
        let member_grant = |members: &[plumb_syntax::span::Spanned<Member>]| {
            members
                .iter()
                .any(|member| matches!(&member.node, Member::Assume(paths) if has_reference(paths)))
        };
        if doc.module().items.iter().any(|item| match &item.kind {
            ItemKind::Theory {
                without, members, ..
            } => has_reference(without) || member_grant(members),
            ItemKind::Mixin {
                members,
                predictions,
                ..
            } => {
                member_grant(members) || predictions.iter().any(|item| prediction_grant(&item.kind))
            }
            kind => prediction_grant(kind),
        }) {
            return self.qualified(name).filter(|target| match target {
                Target::Entry(symbol) | Target::Module(_, Some(symbol)) => {
                    symbol.detail() == "assumptions" || symbol.detail().starts_with("assumption ·")
                }
                Target::Module(_, None) => false,
            });
        }

        if let Some(symbol) = doc
            .symbols()
            .iter()
            .find_map(|symbol| symbol.at_selection(offset))
        {
            match symbol.detail() {
                "include" | "assume" => return self.qualified(name),
                "obligation" | "arm" | "audit" | "free" => {}
                _ => return Some(Target::Entry(symbol)),
            }
        }
        let prediction = doc.module().items.iter().find(|item| {
            matches!(item.kind, ItemKind::Predict { .. }) && contains(item.span, offset)
        });
        if let Some(symbol) = doc
            .symbols()
            .iter()
            .find_map(|symbol| symbol.local(name, offset))
        {
            return Some(Target::Entry(symbol));
        }
        if let Some(ItemKind::Predict { theory, arms, .. }) = prediction.map(|item| &item.kind)
            && arms.iter().any(|arm| contains(arm.body.span, offset))
            && let Some(target) = self.theory_member(&theory.dotted(), name)
        {
            return Some(target);
        }
        if let Some(theory) = doc
            .symbols()
            .iter()
            .find(|symbol| symbol.detail() == "theory" && contains(symbol.span, offset))
            && let Some(target) = self.theory_member(&theory.name, name)
        {
            return Some(target);
        }
        if let Some(mixin) = doc
            .symbols()
            .iter()
            .find(|symbol| symbol.detail() == "mixin" && contains(symbol.span, offset))
            && let Some(target) = self.mixin_member(&mixin.name, name)
        {
            return Some(target);
        }
        if let Some((module, original)) = snapshot.resolved.symbol_origins.get(name) {
            return self.origin(module, original);
        }
        if let Some(open) = snapshot.resolved.open_obligations.get(name) {
            return self.qualified(&open.scope)?.member(name);
        }
        if let Some((base, member)) = name.rsplit_once('.')
            && let Some(target) = self.theory_member(base, member).or_else(|| {
                self.qualified(base)
                    .and_then(|target| target.member(member))
            })
        {
            return Some(target);
        }
        self.qualified(name)
    }

    fn qualified(&self, name: &str) -> Option<Target<'_>> {
        let snapshot = self.snapshot.as_ref()?;
        if let Some((module, original)) = snapshot.resolved.symbol_origins.get(name)
            && let Some(target) = self.origin(module, original)
        {
            return Some(target);
        }
        for (index, _) in name.rmatch_indices('.') {
            let module = &name[..index];
            let original = &name[index + 1..];
            if snapshot
                .resolved
                .symbol_origins
                .values()
                .any(|origin| origin.0 == module && origin.1 == original)
            {
                return self.origin(module, original);
            }
        }
        None
    }

    fn theory_member(&self, base: &str, member: &str) -> Option<Target<'_>> {
        let snapshot = self.snapshot.as_ref()?;
        let (_, theory) = snapshot.resolved.theories.get_key_value(base).or_else(|| {
            snapshot
                .resolved
                .symbol_origins
                .iter()
                .find_map(|(key, (module, name))| {
                    let qualified = base.strip_prefix(module)?.strip_prefix('.')?;
                    (qualified == name)
                        .then(|| snapshot.resolved.theories.get_key_value(key))
                        .flatten()
                })
        })?;
        if let Some(owner) = theory
            .member_mixins
            .get(member)
            .map(|origin| origin.mixin.as_str())
            .or_else(|| theory.origins.get(member).map(String::as_str))
        {
            let (module, original) = snapshot.resolved.symbol_origins.get(owner)?;
            return self.origin(module, original)?.member(member);
        }

        let mixin = snapshot.resolved.bridges.values().find_map(|bridge| {
            let mixin = bridge.mixin.as_deref()?;
            (bridge.theory == theory.name
                && bridge
                    .name
                    .rsplit_once(").")
                    .is_some_and(|(_, local)| local == member))
            .then_some(mixin)
        })?;
        self.mixin_member(mixin, member)
    }

    fn mixin_member(&self, mixin: &str, member: &str) -> Option<Target<'_>> {
        let p = &self.snapshot.as_ref()?.resolved;
        let mut todo = vec![mixin.to_owned()];
        let mut seen = BTreeSet::new();
        while let Some(name) = todo.pop() {
            let Some((module, original)) = p.symbol_origins.get(&name) else {
                continue;
            };
            if !seen.insert((module, original)) {
                continue;
            }
            if let Some(target) = self
                .origin(module, original)
                .and_then(|target| target.member(member))
            {
                return Some(target);
            }
            if let Some(ItemKind::Mixin { members, .. }) =
                p.mixins.get(&name).map(|item| &item.kind)
            {
                todo.extend(
                    members
                        .iter()
                        .rev()
                        .filter_map(|member| match &member.node {
                            Member::Include(path) => Some(path.dotted()),
                            _ => None,
                        }),
                );
            }
        }
        None
    }

    fn origin(&self, module: &str, original: &str) -> Option<Target<'_>> {
        if module == "<entry>" {
            return Some(Target::Entry(find_symbol(&self.doc, original)?));
        }
        let dep = self.snapshot.as_ref()?.dependencies.get(module)?;
        Some(Target::Module(dep, Some(find_symbol(&dep.doc, original)?)))
    }
}

impl<'a> Target<'a> {
    fn member(self, name: &str) -> Option<Self> {
        match self {
            Self::Entry(symbol) => Some(Self::Entry(symbol.member(name)?)),
            Self::Module(dep, Some(symbol)) => Some(Self::Module(dep, Some(symbol.member(name)?))),
            Self::Module(_, None) => None,
        }
    }
}

struct LiveArtifacts<'a> {
    disk: MemoryStore,
    embedded: Option<&'a MemoryStore>,
}

impl ArtifactStore for LiveArtifacts<'_> {
    fn bytes(&self, sha256: &str) -> Option<&[u8]> {
        self.disk
            .bytes(sha256)
            .or_else(|| self.embedded?.bytes(sha256))
    }

    fn sha256_for_path(&self, path: &str) -> Option<&str> {
        self.disk
            .sha256_for_path(path)
            .or_else(|| self.embedded?.sha256_for_path(path))
    }
}

fn local_std(dir: &Path) -> Option<PathBuf> {
    let root = dir.join("std");
    if root.join("lock.json").is_file() || root.join("core.plumb").is_file() {
        root.canonicalize().ok()
    } else {
        None
    }
}

fn std_entry(path: &Path, root: &Path) -> Option<(String, String)> {
    let relative = path.strip_prefix(root).ok()?;
    let stem = relative.to_str()?.strip_suffix(".plumb")?;
    let module = format!("std.{}", stem.replace(std::path::MAIN_SEPARATOR, "."));
    module_path_to_rel_file(&module, Some("std")).ok()?;
    Some((module, format!("std/{}", portable_path(relative)?)))
}

pub(super) fn normalize_path(path: &Path) -> PathBuf {
    if let Ok(resolved) = path.canonicalize() {
        return resolved;
    }
    path.ancestors()
        .skip(1)
        .find_map(|ancestor| {
            let suffix = path.strip_prefix(ancestor).ok()?;
            Some(ancestor.canonicalize().ok()?.join(suffix))
        })
        .unwrap_or_else(|| path.to_owned())
}

fn portable_path(path: &Path) -> Option<String> {
    Some(path.to_str()?.replace(std::path::MAIN_SEPARATOR, "/"))
}

pub(super) fn uri_path(uri: &str) -> Option<PathBuf> {
    let rest = uri.strip_prefix("file://")?;
    let (host, encoded) = rest.split_at(rest.find('/')?);
    if encoded.contains(['?', '#']) {
        return None;
    }
    let mut decoded = Vec::new();
    let mut bytes = encoded.bytes();
    while let Some(byte) = bytes.next() {
        decoded.push(if byte == b'%' {
            let high = char::from(bytes.next()?).to_digit(16)? as u8;
            let low = char::from(bytes.next()?).to_digit(16)? as u8;
            high * 16 + low
        } else {
            byte
        });
    }
    let path = String::from_utf8(decoded).ok()?;
    if path.contains('\0') {
        return None;
    }
    let local = host.is_empty() || host.eq_ignore_ascii_case("localhost");
    #[cfg(windows)]
    {
        if local {
            Some(PathBuf::from(path.strip_prefix('/')?))
        } else {
            Some(PathBuf::from(format!("//{host}{path}")))
        }
    }
    #[cfg(not(windows))]
    {
        local.then(|| PathBuf::from(path))
    }
}

fn path_uri(path: &Path) -> Option<String> {
    let mut uri = "file://".to_owned();
    #[cfg(windows)]
    let text = {
        let normalized = path.to_str()?.replace('\\', "/");
        let normal = normalized.strip_prefix("//?/").unwrap_or(&normalized);
        if let Some(unc) = normal
            .strip_prefix("UNC/")
            .or_else(|| normal.strip_prefix("//"))
        {
            unc.to_owned()
        } else {
            format!("/{normal}")
        }
    };
    #[cfg(not(windows))]
    let text = path.to_str()?;
    for byte in text.bytes() {
        if byte.is_ascii_alphanumeric() || matches!(byte, b'/' | b'-' | b'.' | b'_' | b'~' | b':') {
            uri.push(char::from(byte));
        } else {
            write!(uri, "%{byte:02X}").ok()?;
        }
    }
    Some(uri)
}
