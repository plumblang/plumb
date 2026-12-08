use super::memo::{BUILD_ID, CertificateMemory, CheckedModuleId, DiskMemo};
use crate::evidence::sha256_hex;
use crate::loader::{LoadedProgram, module_file_refs};
use plumb_check::module_cache::{
    ModuleCacheKeyInput, ModuleResults, Seeds, check_upstream, context_sha256, interface_sha256,
    module_cache_key, seed_requests,
};
use plumb_check::{MemoryStore, ParseCache, Prepared};
use plumb_domain::ArtifactStore;
use plumb_evaluate::linalg::CertificateSession;
use plumb_stdlib::is_std_module;
use plumb_syntax::canonical::canonical_module;
use plumb_syntax::span::{FileId, SourceFile};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::rc::Rc;
use std::sync::Arc;

/// Module cache activity, reported outside receipts and `--json` payloads.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ModuleStats {
    /// Checked modules reused from memory or the private cache.
    pub reused: usize,
    /// Upstream modules checked because no stored result matched.
    pub checked: usize,
    /// Upstream obligations whose verdict was reused instead of re-evaluated.
    pub obligations_reused: usize,
}

impl ModuleStats {
    pub fn since(self, before: ModuleStats) -> ModuleStats {
        ModuleStats {
            reused: self.reused - before.reused,
            checked: self.checked - before.checked,
            obligations_reused: self.obligations_reused - before.obligations_reused,
        }
    }
}

/// State shared across checks: checked modules, always backed by the private cache
/// when it is enabled, and, in a long-lived server, the checked modules and dense-covariance
/// certificates held in memory.
#[derive(Default)]
pub struct CheckCache {
    memory: Option<BTreeMap<String, Arc<ModuleResults>>>,
    certificates: Option<Rc<CertificateMemory>>,
    pub stats: ModuleStats,
}

/// What a dependent observes of a module through an import.
#[derive(Clone)]
struct Interface {
    sha256: String,
    data: BTreeMap<String, Option<String>>,
    imports: BTreeMap<String, String>,
}

struct Interfaces<'a> {
    modules: &'a BTreeMap<String, SourceFile>,
    parses: &'a mut ParseCache,
    store: &'a MemoryStore,
    root: &'a Path,
    std_lock_sha256: &'a str,
    done: BTreeMap<String, Option<Interface>>,
    active: BTreeSet<String>,
}

impl Interfaces<'_> {
    fn data(&mut self, name: &str) -> Option<BTreeMap<String, Option<String>>> {
        if is_std_module(name) {
            return Some(BTreeMap::new());
        }
        let parsed = self.parses.get(self.modules.get(name)?);
        let refs = module_file_refs(self.root, &parsed.module)?;
        Some(
            refs.into_iter()
                .map(|path| {
                    let sha = self.store.sha256_for_path(&path).map(str::to_owned);
                    (path, sha)
                })
                .collect(),
        )
    }

    fn imports(&mut self, name: &str) -> Option<BTreeMap<String, String>> {
        let parsed = self.parses.get(self.modules.get(name)?);
        let mut names: BTreeSet<String> = parsed
            .module
            .imports
            .iter()
            .map(|i| i.path.dotted())
            .collect();
        if name != "std.core" && self.modules.contains_key("std.core") {
            names.insert("std.core".to_owned());
        }
        names
            .into_iter()
            .map(|import| Some((import.clone(), self.interface(&import)?.sha256)))
            .collect()
    }

    fn interface(&mut self, name: &str) -> Option<Interface> {
        if let Some(done) = self.done.get(name) {
            return done.clone();
        }
        if !self.active.insert(name.to_owned()) {
            return None;
        }
        let interface = self.describe(name);
        self.active.remove(name);
        self.done.insert(name.to_owned(), interface.clone());
        interface
    }

    fn describe(&mut self, name: &str) -> Option<Interface> {
        let data = self.data(name)?;
        let imports = self.imports(name)?;
        let sha256 = if is_std_module(name) {
            // The standard library lock pins every std module's exact bytes.
            interface_sha256(
                name,
                self.std_lock_sha256,
                &BTreeMap::new(),
                &BTreeMap::new(),
            )
        } else {
            let parsed = self.parses.get(self.modules.get(name)?);
            interface_sha256(name, &canonical_module(&parsed.module), &data, &imports)
        };
        Some(Interface {
            sha256,
            data,
            imports,
        })
    }
}

/// The identity a checked module is stored and looked up under.
struct ModuleKey {
    module: String,
    key: String,
    source_sha256: String,
    interface_sha256: String,
}

impl ModuleKey {
    fn id(&self) -> CheckedModuleId<'_> {
        CheckedModuleId {
            key: &self.key,
            module: &self.module,
            source_sha256: &self.source_sha256,
            interface_sha256: &self.interface_sha256,
        }
    }
}

impl CheckCache {
    /// Seeds `prepared` with the kernel results of upstream claims and fits from checked
    /// modules, evaluating and storing those that are missing. Without a private cache or
    /// memory-backed server nothing is seeded, so every obligation is evaluated in place.
    /// `selection` names the audit theory, scope, witness and fix of the run, empty for a check.
    pub fn seed(
        &mut self,
        prepared: &mut Prepared,
        loaded: &mut LoadedProgram,
        selection: &str,
        disk: Option<&DiskMemo>,
        session: &CertificateSession,
    ) {
        if disk.is_none() && self.memory.is_none() {
            return;
        }
        let requests = seed_requests(prepared);
        if requests.is_empty() {
            return;
        }
        let context = context_sha256(prepared, selection);
        let by_file: BTreeMap<FileId, String> = loaded
            .modules
            .iter()
            .filter(|(_, source)| source.id != loaded.entry_file.id)
            .map(|(name, source)| (source.id, name.clone()))
            .collect();
        let mut owners = BTreeMap::new();
        {
            let mut interfaces = Interfaces {
                modules: &loaded.modules,
                parses: &mut loaded.parses,
                store: &loaded.store,
                root: &loaded.workspace_root,
                std_lock_sha256: &loaded.std_lock_sha256,
                done: BTreeMap::new(),
                active: BTreeSet::new(),
            };
            for file in requests.keys() {
                let Some(name) = by_file.get(file) else {
                    continue;
                };
                let Some(interface) = interfaces.interface(name) else {
                    continue;
                };
                let source_sha256 = sha256_hex(loaded.modules[name].text.as_bytes());
                let key = module_cache_key(&ModuleCacheKeyInput {
                    build_id: BUILD_ID,
                    std_lock_sha256: &loaded.std_lock_sha256,
                    module: name,
                    source_sha256: &source_sha256,
                    data: &interface.data,
                    imports: &interface.imports,
                    context_sha256: &context,
                });
                owners.insert(
                    *file,
                    ModuleKey {
                        module: name.clone(),
                        key,
                        source_sha256,
                        interface_sha256: interface.sha256,
                    },
                );
            }
        }
        let mut seeds = Seeds::default();
        let mut missing = BTreeMap::new();
        for (file, owner) in &owners {
            let key = &owner.key;
            let results = if let Some(results) =
                self.memory.as_ref().and_then(|memory| memory.get(key))
            {
                Arc::clone(results)
            } else if let Some(results) = disk.and_then(|disk| disk.checked_module(&owner.id())) {
                self.remember(key, Arc::new(results))
            } else {
                missing.insert(*file, requests[file].clone());
                continue;
            };
            self.stats.reused += 1;
            self.stats.obligations_reused += results.seed(&requests[file], &mut seeds);
        }
        if !missing.is_empty() {
            for (file, results) in check_upstream(prepared, &missing, &seeds, session) {
                let owner = &owners[&file];
                self.stats.checked += 1;
                if let Some(disk) = disk {
                    disk.save_checked_module(&owner.id(), &results);
                }
                let results = self.remember(&owner.key, Arc::new(results));
                self.stats.obligations_reused += results.seed(&requests[&file], &mut seeds);
            }
        }
        if !seeds.is_empty() {
            prepared.seed(seeds);
        }
    }

    /// A cache that also keeps checked modules and certificates in memory for the life of a server.
    pub fn in_memory() -> Self {
        Self {
            memory: Some(BTreeMap::new()),
            certificates: Some(Rc::default()),
            stats: ModuleStats::default(),
        }
    }

    pub(super) fn certificates(&self) -> Option<Rc<CertificateMemory>> {
        self.certificates.clone()
    }

    fn remember(&mut self, key: &str, results: Arc<ModuleResults>) -> Arc<ModuleResults> {
        if let Some(memory) = &mut self.memory {
            memory.insert(key.to_owned(), Arc::clone(&results));
        }
        results
    }

    /// Drops everything held in memory; the private cache is untouched.
    pub fn clear_memory(&mut self) {
        if let Some(memory) = &mut self.memory {
            memory.clear();
        }
        if let Some(certificates) = &self.certificates {
            certificates.borrow_mut().clear();
        }
    }
}
