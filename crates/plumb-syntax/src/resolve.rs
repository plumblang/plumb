mod composition;
mod empirical;
mod methods;
mod units;

use crate::ast::{
    Arm, BUILTIN_PREFIX, BindingValue, Coordinate, Decimal, Def, Domain, Expr, ExprKind, Goal,
    Ident, Item, ItemKind, Judge, MATH_BUILTINS, Member, Module, Ode, Param, Path, Pin, Prop,
    ROLE_REF, ScopeEntry, ScopePolicy, SelectMode, Stage, Type, TypeArg, is_alpha_cut, role_leaf,
    visit_names,
};
use crate::diag::{Code, Diagnostic, Label};
use crate::elab::ArtifactLookup;
use crate::ir::ResolvedCorrelation;
use crate::ir::{
    ArtifactKind, Discharge, ResolvedArtifact, ResolvedAssumption, ResolvedBounded, ResolvedBridge,
    ResolvedClaim, ResolvedCompare, ResolvedCondition, ResolvedConvention, ResolvedDef,
    ResolvedNuisance, ResolvedObservable, ResolvedOpen, ResolvedProgram, ResolvedReduction,
    ResolvedRole, ResolvedScope, ResolvedTable, ResolvedTheory, ResolvedUnit, TheoryConstraint,
    role_type_dim, stated_ode, symbol_id, type_arg_dim,
};
use crate::parser::parse;
use crate::span::{FileId, SourceFile, Span, Spanned};
use crate::{ast::FitClause, ir::ResolvedFit};
use plumb_domain::AssumptionKind;
use plumb_stdlib::{EMBEDDED_STD, STD_FILE_ID_BASE};
use std::collections::{BTreeMap, BTreeSet, btree_map::Entry};

const PRELUDE_FUNCTIONS: &[&str] = &[
    "sum",
    "prod",
    "integral",
    "range",
    "gaussian",
    "published_null",
    "published_limit",
    "published_interval",
    "joint",
    "coincidence",
];

const PRELUDE_CONSTANTS: &[&str] = &["inf", "ones", "pi"];
pub fn is_prelude_symbol(name: &str) -> bool {
    PRELUDE_CONSTANTS.contains(&name)
        || PRELUDE_FUNCTIONS.contains(&name)
        || MATH_BUILTINS.contains(&name)
}

const FOLD_OPERATORS: &[&str] = &["sum", "prod", "integral", "certified_root"];
const ASSUMPTION_KINDS: &[(&str, AssumptionKind)] = &[
    ("PhysicalOntology", AssumptionKind::PhysicalOntology),
    ("RegimeApproximation", AssumptionKind::RegimeApproximation),
    (
        "NumericalApproximation",
        AssumptionKind::NumericalApproximation,
    ),
    (
        "CalibrationAndInstrument",
        AssumptionKind::CalibrationAndInstrument,
    ),
    ("StatisticalModel", AssumptionKind::StatisticalModel),
    ("MathematicalPremise", AssumptionKind::MathematicalPremise),
];

#[doc(hidden)]
pub const ENTRY: &str = "<entry>";
#[doc(hidden)]
pub const PRELUDE: &str = "std.core";

/// How an item reaches the program.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Load {
    Entry,
    /// Named in a selective import, `at` its local name there.
    Selected {
        at: Span,
    },
    /// Every item of a wildcard-imported module.
    Wildcard,
    /// Every item of the prelude, which no entry asks for by name.
    Prelude,
    /// An item that a selected item of the same module depends on.
    Dependency,
    /// An unselected declaration available only to dependency discovery.
    Candidate,
}

pub fn std_modules() -> BTreeMap<String, SourceFile> {
    let mut out = BTreeMap::new();
    for (idx, (module_name, rel_path, text)) in EMBEDDED_STD.iter().enumerate() {
        out.insert(
            (*module_name).to_string(),
            SourceFile::with_id(
                FileId(STD_FILE_ID_BASE + idx as u32),
                (*rel_path).to_string(),
                (*text).to_string(),
            ),
        );
    }
    out
}

fn embedded_core() -> (usize, &'static str, &'static str) {
    let (index, (_, path, text)) = EMBEDDED_STD
        .iter()
        .enumerate()
        .find(|(_, (name, _, _))| *name == PRELUDE)
        .expect("the standard library embeds std.core");
    (index, path, text)
}

pub(crate) fn embedded_core_text() -> &'static str {
    embedded_core().2
}

pub(crate) fn embedded_core_source() -> SourceFile {
    let (index, path, text) = embedded_core();
    SourceFile::with_id(FileId(STD_FILE_ID_BASE + index as u32), path, text)
}

fn embedded_prelude() -> &'static Module {
    static CORE: std::sync::OnceLock<Module> = std::sync::OnceLock::new();
    CORE.get_or_init(|| parse(&embedded_core_source()).module)
}

/// The unit scales the embedded std.core declares, keyed by symbol.
pub fn std_units() -> BTreeMap<String, ResolvedUnit> {
    units::unit_table(embedded_prelude()).0
}

pub fn resolve_modules(modules: &[Module]) -> (ResolvedProgram, Vec<Diagnostic>) {
    let std_sources = std_modules();
    let library: BTreeMap<String, Module> = std_sources
        .iter()
        .map(|(name, src)| (name.clone(), parse(src).module))
        .collect();
    resolve_program(modules, &library, &BTreeSet::new())
}

pub fn resolve_program(
    entry_modules: &[Module],
    library: &BTreeMap<String, Module>,
    entry_names: &BTreeSet<String>,
) -> (ResolvedProgram, Vec<Diagnostic>) {
    resolve_with_witness(
        entry_modules,
        library,
        entry_names,
        &mut BTreeMap::new(),
        None,
        ArtifactLookup::default(),
        &BTreeSet::new(),
    )
}

/// The declaration namespace before path rewriting and member inheritance.
#[derive(Default)]
pub struct WitnessScope {
    program: ResolvedProgram,
    names: Names,
}

impl WitnessScope {
    pub fn resolve(&self, witness: &mut BTreeMap<String, Expr>) -> Vec<Diagnostic> {
        let mut diagnostics = Vec::new();
        let mut resolver = Resolver::new(&self.program, &self.names, &mut diagnostics);
        resolver.check_witness(witness);
        apply_rewrites(&resolver.rewrites, &mut diagnostics, |apply| {
            witness_paths(witness, apply)
        });
        diagnostics
    }
}

pub fn resolve_with_witness(
    entry_modules: &[Module],
    library: &BTreeMap<String, Module>,
    entry_names: &BTreeSet<String>,
    witness: &mut BTreeMap<String, Expr>,
    witness_scope: Option<&mut WitnessScope>,
    artifacts: ArtifactLookup<'_>,
    candidate_files: &BTreeSet<crate::span::FileId>,
) -> (ResolvedProgram, Vec<Diagnostic>) {
    let mut declarations = Declarations::default();
    let mut imported_locals = BTreeMap::new();
    let mut pending = Vec::new();
    let mut wildcard_loaded: BTreeSet<String> = BTreeSet::new();

    // Collect entry module items first so entry declarations and obligations are authoritative.
    for module in entry_modules {
        for item in &module.items {
            declarations.collect(item, ENTRY, None, Load::Entry);
        }
    }

    // Always pull `std.core` as implicit prelude unless checking `std.core` itself.
    if !entry_names.contains(PRELUDE) && library.contains_key(PRELUDE) {
        pending.push((PRELUDE.to_string(), None));
    }

    let entry_node = match (entry_modules, entry_names.iter().next()) {
        ([_], Some(name)) if entry_names.len() == 1 => name.clone(),
        _ => ENTRY.to_string(),
    };
    for module in entry_modules {
        record_imports(&mut declarations.program, &entry_node, module);
    }

    // Give entry selections their requested keys before collecting other imports.
    for module in entry_modules {
        for import in &module.imports {
            let name = import.path.dotted();
            if entry_names.contains(&name) {
                declarations.program.imports.insert(name);
                continue;
            }
            let Some(lib_mod) = library.get(&name) else {
                declarations.diagnostics.push(unknown_import(
                    import.path.span,
                    &name,
                    library.keys().chain(entry_names).map(String::as_str),
                ));
                continue;
            };
            if import.items.is_empty() {
                declarations.program.imports.insert(name.clone());
                pending.push((name, None));
                continue;
            }
            let mut selected = Vec::new();
            for item_sel in &import.items {
                let local = item_sel.local_name();
                if !declare(
                    &mut imported_locals,
                    local.text.clone(),
                    local.span,
                    &mut declarations.diagnostics,
                ) {
                    continue;
                }
                let Some(index) = export_index(
                    lib_mod,
                    &name,
                    &item_sel.name,
                    &mut declarations.diagnostics,
                ) else {
                    continue;
                };
                declarations
                    .program
                    .import_items
                    .entry(name.clone())
                    .or_default()
                    .insert(local.text.clone(), item_sel.name.text.clone());
                declarations
                    .names
                    .selections
                    .entry(ENTRY.into())
                    .or_default()
                    .insert(
                        local.text.clone(),
                        (name.clone(), item_sel.name.text.clone()),
                    );
                let rename = (local.text != item_sel.name.text).then_some(local.text.as_str());
                declarations.collect(
                    &lib_mod.items[index],
                    &name,
                    rename,
                    Load::Selected { at: local.span },
                );
                selected.push(index);
            }
            if !selected.is_empty() {
                pending.push((name, Some(selected)));
            }
        }
    }
    let mut expanded = BTreeSet::new();
    let mut selections: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    while let Some((name, selection)) = pending.pop() {
        let Some(module) = library.get(&name) else {
            continue;
        };
        if entry_names.contains(&name) {
            continue;
        }
        if let Some(indices) = selection {
            selections.entry(name.clone()).or_default().extend(indices);
        } else if wildcard_loaded.insert(name.clone()) {
            let load = if name == PRELUDE {
                Load::Prelude
            } else {
                Load::Wildcard
            };
            for item in &module.items {
                declarations.collect(item, &name, None, load);
            }
        }
        if !expanded.insert(name.clone()) {
            continue;
        }
        record_imports(&mut declarations.program, &name, module);
        let mut locals = module
            .items
            .iter()
            .filter_map(|item| Some((item_name(item)?, item.span)))
            .collect();
        for import in &module.imports {
            let target = import.path.dotted();
            if entry_names.contains(&target) {
                continue;
            }
            let Some(dependency) = library.get(&target) else {
                declarations.diagnostics.push(unknown_import(
                    import.path.span,
                    &target,
                    library.keys().chain(entry_names).map(String::as_str),
                ));
                continue;
            };
            if import.items.is_empty() {
                pending.push((target, None));
                continue;
            }
            let mut selected = Vec::new();
            for selection in &import.items {
                let local = selection.local_name();
                if !declare(
                    &mut locals,
                    local.text.clone(),
                    local.span,
                    &mut declarations.diagnostics,
                ) {
                    continue;
                }
                let Some(index) = export_index(
                    dependency,
                    &target,
                    &selection.name,
                    &mut declarations.diagnostics,
                ) else {
                    continue;
                };
                declarations.collect(&dependency.items[index], &target, None, Load::Dependency);
                declarations
                    .names
                    .selections
                    .entry(name.clone())
                    .or_default()
                    .insert(
                        local.text.clone(),
                        (target.clone(), selection.name.text.clone()),
                    );
                selected.push(index);
            }
            pending.push((target, Some(selected)));
        }
    }
    let core_entry = entry_node == PRELUDE && candidate_files.is_empty();
    let core = if core_entry {
        &entry_modules[0]
    } else if let Some(core) = library.get(PRELUDE) {
        core
    } else {
        embedded_prelude()
    };
    let (table, diagnostics) = units::unit_table(core);
    let modules = entry_modules.iter().filter(|_| !core_entry).chain(
        expanded
            .iter()
            .filter(|name| *name != PRELUDE)
            .filter_map(|name| library.get(name)),
    );
    declarations
        .diagnostics
        .extend(modules.clone().flat_map(units::misplaced));
    if diagnostics.is_empty() {
        let additional = modules.chain([core]).flat_map(|m| &m.unit_uses);
        for symbol in additional.filter(|s| !table.contains_key(&s.text)) {
            declarations.diagnostics.push(Diagnostic::syntax_error(
                Code::UnknownUnit,
                symbol.span,
                format!("unknown unit `{}`", symbol.text),
                "parse the module with the same standard library used to check it",
            ));
        }
    }
    declarations.program.units = table;
    declarations.diagnostics.extend(diagnostics);
    selections.retain(|module, indices| !indices.is_empty() && !wildcard_loaded.contains(module));
    declarations
        .names
        .index_import_scopes(&declarations.program, &entry_node);
    load_selection_dependencies(&mut declarations, library, &selections, witness, artifacts);

    declarations
        .program
        .candidate_files
        .clone_from(candidate_files);
    composition::instantiate(&mut declarations);
    let rewrites = Resolver::new(
        &declarations.program,
        &declarations.names,
        &mut declarations.diagnostics,
    )
    .check_program(witness);
    if let Some(scope) = witness_scope {
        scope.program = declarations.program.clone();
        scope.names = declarations.names.clone();
    }
    declarations.program.names = std::mem::take(&mut declarations.names);
    apply_rewrites(&rewrites, &mut declarations.diagnostics, |apply| {
        for_each_path(&mut declarations.program, apply);
        witness_paths(witness, apply);
    });
    declarations.program.entry_is_std = !entry_names.is_empty()
        && entry_names
            .iter()
            .all(|name| plumb_stdlib::is_std_module(name));
    attach_claim_discharges(
        &mut declarations.program,
        &declarations.restating,
        &mut declarations.diagnostics,
    );
    composition::finish(&mut declarations);
    inherit_theory_members(&mut declarations.program, &mut declarations.diagnostics);
    infer_scalar_units(&mut declarations.program);
    methods::select(&mut declarations.program, &mut declarations.diagnostics);
    (declarations.program, declarations.diagnostics)
}

fn unknown_import<'a>(
    span: Span,
    name: &str,
    available: impl IntoIterator<Item = &'a str>,
) -> Diagnostic {
    error(
        Code::UnknownImport,
        span,
        format!("unknown import `{name}`"),
    )
    .with_suggestion(
        name,
        available
            .into_iter()
            .chain(EMBEDDED_STD.iter().map(|(module, _, _)| *module)),
    )
}

fn export_index(
    module: &Module,
    owner: &str,
    name: &Ident,
    diagnostics: &mut Vec<Diagnostic>,
) -> Option<usize> {
    let index = module
        .items
        .iter()
        .position(|item| item_name(item).as_deref() == Some(&name.text));
    if index.is_none() {
        diagnostics.push(
            unresolved(name.span, &name.text, &format!("an export of `{owner}`")).with_suggestion(
                &name.text,
                module
                    .items
                    .iter()
                    .filter_map(item_name)
                    .collect::<Vec<_>>()
                    .iter()
                    .map(String::as_str),
            ),
        );
    }
    index
}

fn conditioning_labels(item: &Item) -> impl Iterator<Item = &str> {
    let stages = match &item.kind {
        ItemKind::Observable { stages, .. } => stages.as_slice(),
        _ => &[],
    };
    stages.iter().filter_map(|stage| match &stage.node {
        Stage::Conditioned { on, .. } => Some(on.text.as_str()),
        _ => None,
    })
}

type References = BTreeMap<String, BTreeSet<String>>;

struct SelectionReach<'p> {
    symbols: BTreeSet<String>,
    roles: BTreeSet<(&'p str, &'p str)>,
    provided_roles: BTreeSet<&'p str>,
    role_sources: BTreeSet<String>,
}

impl<'p> SelectionReach<'p> {
    fn add_role_needs(&mut self, key: &str, lookup: &Resolver<'p>, artifacts: ArtifactLookup<'_>) {
        if self.role_sources.insert(key.to_owned()) {
            let needs = lookup.needed_roles(key, self, artifacts);
            for (requester, role) in needs {
                self.symbols.insert(role.to_owned());
                self.roles.insert((requester, role));
            }
        }
    }
}

fn load_selection_dependencies(
    declarations: &mut Declarations,
    library: &BTreeMap<String, Module>,
    selections: &BTreeMap<String, Vec<usize>>,
    witness: &BTreeMap<String, Expr>,
    artifacts: ArtifactLookup<'_>,
) {
    if selections.is_empty() {
        return;
    }
    // Resolve against all of each selected module's own declarations, without exposing unselected
    // names to the flat namespace or reporting errors from items outside the resulting closure.
    let mut candidates = Declarations {
        program: declarations.program.clone(),
        names: declarations.names.clone(),
        ..Declarations::default()
    };
    for name in selections.keys() {
        for item in &library[name].items {
            candidates.collect(item, name, None, Load::Candidate);
        }
    }
    let mut references = References::new();
    let mut reads = empirical::Reads::default();
    let mut resolver = Resolver::new(
        &candidates.program,
        &candidates.names,
        &mut candidates.diagnostics,
    );
    resolver.references = Some(&mut references);
    composition::require_composition(&mut resolver);
    if !resolver.program.mixins.is_empty() {
        composition::instantiate(&mut candidates);
        resolver = Resolver::new(
            &candidates.program,
            &candidates.names,
            &mut candidates.diagnostics,
        );
        resolver.references = Some(&mut references);
    }
    resolver.reads = Some(&mut reads);
    resolver.check_program(witness);
    let lookup = Resolver::new(
        &candidates.program,
        &candidates.names,
        &mut candidates.diagnostics,
    );
    reads.retain_sources(
        &lookup,
        selections,
        &declarations.program,
        &mut references,
        artifacts,
    );
    for (key, artifact) in &lookup.program.artifacts {
        let owner = lookup.module_of(key);
        if let (Some(record), Some((path, _))) = (&artifact.provenance, &artifact.from)
            && selections.contains_key(owner)
        {
            declarations.program.selection_provenance.push((
                plumb_stdlib::is_std_module(owner),
                path.value.clone(),
                record.clone(),
            ));
        }
        if !matches!(artifact.kind, ArtifactKind::Matrix | ArtifactKind::Axes) {
            continue;
        }
        for raw in artifacts.names(owner, artifact).into_iter().flatten() {
            let dependencies = match artifact.kind {
                ArtifactKind::Matrix => lookup
                    .direct_binding(owner, &raw)
                    .and_then(|(key, member)| member.is_none().then_some(key))
                    .into_iter()
                    .collect(),
                _ => {
                    lookup
                        .program
                        .axes_role_candidates(&raw, |role, qualified| {
                            lookup
                                .names
                                .role_visible(lookup.program, owner, role, qualified)
                        })
                        .0
                }
            };
            references
                .entry(key.clone())
                .or_default()
                .extend(dependencies.into_iter().map(str::to_owned));
        }
    }
    let loaded = &declarations.program.symbol_origins;
    let symbols: BTreeSet<_> = loaded
        .keys()
        .cloned()
        .chain(
            loaded
                .keys()
                .map(String::as_str)
                .chain(["<witness>"])
                .flat_map(|key| references.get(key).into_iter().flatten().cloned()),
        )
        .collect();
    let provided_roles: BTreeSet<_> = declarations
        .program
        .reductions
        .iter()
        .flat_map(|(key, rule)| {
            let lookup = &lookup;
            let owner = lookup.module_of(key);
            rule.targets
                .iter()
                .filter_map(move |role| lookup.declared_role(owner, role))
        })
        .collect();
    let mut reached = SelectionReach {
        symbols: symbols.clone(),
        roles: BTreeSet::new(),
        provided_roles,
        role_sources: BTreeSet::new(),
    };
    for key in &symbols {
        reached.add_role_needs(key, &lookup, artifacts);
    }
    let mut closures = BTreeMap::new();
    // A selection in one module can activate a relation in another. Close over both the
    // relations and the dependencies they add before collecting any candidates for real.
    loop {
        let before = (reached.symbols.len(), reached.roles.len());
        for (name, selected) in selections {
            let items = same_module_closure(
                &library[name],
                name,
                selected,
                &lookup,
                &references,
                &mut reached,
                artifacts,
            );
            closures.insert(name, items);
        }
        if (reached.symbols.len(), reached.roles.len()) == before {
            break;
        }
    }
    for (name, items) in closures {
        for item in items {
            declarations.collect(item, name, None, Load::Dependency);
        }
    }
}

/// The same-module dependencies of the selected items, in module order.
fn same_module_closure<'m, 'p>(
    module: &'m Module,
    owner: &str,
    selected: &[usize],
    lookup: &Resolver<'p>,
    references: &References,
    global: &mut SelectionReach<'p>,
    artifacts: ArtifactLookup<'_>,
) -> Vec<&'m Item> {
    let Some(exports) = lookup.names.exports.get(owner) else {
        return Vec::new();
    };
    let keys: Vec<_> = module
        .items
        .iter()
        .map(|item| {
            item_name(item)
                .and_then(|name| exports.get(&name))
                .map(String::as_str)
        })
        .collect();
    let mut by_key = BTreeMap::new();
    let mut by_label: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    let mut attached: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    let mut correlations = Vec::new();
    let mut supersessions = Vec::new();
    let mut rules = Vec::new();
    let mut roles = Vec::new();
    let observable_owner = |path: &Path| {
        let key = lookup.denoted_observable(owner, &path.dotted())?;
        let key = match lookup.program.fit_target(&key) {
            Some((fit, _, Some(_))) => fit.clone(),
            _ => key,
        };
        Some(
            lookup
                .program
                .symbol_origins
                .get(&key)
                .and_then(|(module, original)| lookup.names.exports.get(module)?.get(original))
                .cloned()
                .unwrap_or(key),
        )
    };
    let role_key = |path: &Path| lookup.declared_role(owner, path);
    for (index, item) in module.items.iter().enumerate() {
        if let Some(key) = keys[index] {
            by_key.entry(key).or_insert(index);
        }
        for label in conditioning_labels(item) {
            by_label.entry(label).or_default().push(index);
        }
        match &item.kind {
            ItemKind::Scope { entries, .. } => {
                for entry in entries {
                    if let ScopeEntry::Open { name, .. } = &entry.node
                        && let Some(key) = exports.get(&name.dotted())
                    {
                        by_key.entry(key).or_insert(index);
                    }
                }
            }
            ItemKind::Predict { theory, .. } => {
                if let Some(key) = lookup.denoted(owner, &theory.dotted(), &|p, key| {
                    p.theories.contains_key(key)
                }) {
                    attached.entry(key).or_default().push(index);
                }
            }
            ItemKind::Observable { stages, .. } => {
                for stage in stages {
                    if let Stage::Supersedes { target, .. } = &stage.node
                        && let Some(key) = observable_owner(target)
                    {
                        supersessions.push((index, key));
                    }
                }
            }
            ItemKind::Correlated { pair, .. } => {
                if let [Some(a), Some(b)] = pair.each_ref().map(observable_owner) {
                    correlations.push((index, a, b));
                }
            }
            ItemKind::Rule {
                inputs, targets, ..
            } => {
                let inputs: Option<Vec<_>> = inputs.iter().map(role_key).collect();
                let targets: Vec<_> = targets.iter().filter_map(role_key).collect();
                rules.push((index, inputs, targets));
            }
            ItemKind::Role { .. } => roles.push(index),
            _ => {}
        }
    }

    let mut reached = BTreeSet::new();
    let mut expanded = BTreeSet::new();
    let mut todo = selected.to_vec();
    todo.extend(
        by_key
            .iter()
            .filter_map(|(key, index)| global.symbols.contains(*key).then_some(*index)),
    );
    loop {
        while let Some(index) = todo.pop() {
            if !expanded.insert(index) {
                continue;
            }
            let item = &module.items[index];
            if let Some(key) = keys[index] {
                reached.insert(key);
                for path in references.get(key).into_iter().flatten() {
                    reached.insert(path.as_str());
                    todo.extend(by_key.get(path.as_str()));
                }
            }
            todo.extend(conditioning_labels(item).flat_map(|label| &by_label[label]));
            // Rows name roles in the artifact bytes, which are loaded after resolution.
            if matches!(&item.kind, ItemKind::Artifact { ty: Type::Named { name, .. }, .. } if name.text == "Axes")
            {
                todo.extend(&roles);
            }
        }
        for key in &reached {
            todo.extend(attached.get(*key).into_iter().flatten());
        }
        let is_reached = |key: &str| reached.contains(key) || global.symbols.contains(key);
        for (index, target) in &supersessions {
            if is_reached(target) {
                todo.push(*index);
            }
        }
        for (index, a, b) in &correlations {
            if is_reached(a) && is_reached(b) {
                todo.push(*index);
            }
        }

        let reached_roles: BTreeSet<_> = reached
            .iter()
            .filter_map(|key| lookup.program.canonical_role(key))
            .collect();
        let previous_needs = global.roles.len();
        for key in &reached {
            global.add_role_needs(key, lookup, artifacts);
        }
        // A retained rule needs its inputs from its own imports. An observation with an
        // already loaded producer does not pull unrelated alternatives into a selection.
        for (index, inputs, targets) in &rules {
            let needed = targets.iter().any(|&role| {
                global.roles.iter().any(|&(requester, needed)| {
                    role == needed && lookup.names.can_qualify(requester, owner)
                })
            });
            let connected = targets
                .iter()
                .any(|role| reached_roles.contains(role) && !global.provided_roles.contains(role))
                && inputs
                    .as_ref()
                    .is_some_and(|roles| roles.iter().all(|role| reached_roles.contains(role)));
            if needed || connected {
                todo.push(*index);
            }
        }
        todo.retain(|index| !expanded.contains(index));
        if todo.is_empty() && global.roles.len() == previous_needs {
            global
                .symbols
                .extend(reached.into_iter().map(str::to_owned));
            return expanded
                .into_iter()
                .map(|index| &module.items[index])
                .collect();
        }
    }
}

pub(crate) fn resolve_included_nuisance(
    p: &ResolvedProgram,
    artifact: &str,
    raw: &str,
    span: Span,
) -> Result<Option<String>, Box<Diagnostic>> {
    let mut diagnostics = Vec::new();
    let mut resolver = Resolver::new(p, &p.names, &mut diagnostics);
    resolver.module = resolver.module_of(artifact);
    if let Some(diagnostic) = resolver.ambiguous_import(raw, span) {
        return Err(Box::new(diagnostic));
    }
    Ok(resolver
        .direct_binding(resolver.module, raw)
        .and_then(|(key, member)| member.is_none().then(|| key.to_owned())))
}

fn record_imports(program: &mut ResolvedProgram, module_name: &str, module: &Module) {
    let edges = program
        .module_imports
        .entry(module_name.to_string())
        .or_default();
    for import in &module.imports {
        let target = import.path.dotted();
        if import.items.is_empty() {
            program
                .module_wildcard_imports
                .entry(module_name.to_owned())
                .or_default()
                .insert(target.clone());
        }
        if !edges.iter().any(|(t, _)| *t == target) {
            edges.push((target, import.path.span));
        }
    }
}

pub fn item_name(item: &Item) -> Option<String> {
    match &item.kind {
        ItemKind::Fit(fit) => Some(fit.name.text.clone()),
        ItemKind::Assumption { name, .. }
        | ItemKind::AssumptionBundle { name, .. }
        | ItemKind::Scope { name, .. }
        | ItemKind::Role { name, .. } => Some(name.dotted()),
        ItemKind::Release { name, .. }
        | ItemKind::Catalogue { name, .. }
        | ItemKind::Artifact { name, .. }
        | ItemKind::Table { name, .. }
        | ItemKind::Nuisance { name, .. }
        | ItemKind::Convention { name, .. }
        | ItemKind::Bounded { name, .. }
        | ItemKind::Observable { name, .. }
        | ItemKind::Theory { name, .. }
        | ItemKind::Mixin { name, .. }
        | ItemKind::Def(Def { name, .. })
        | ItemKind::Predict { name, .. }
        | ItemKind::Correlated { name, .. }
        | ItemKind::Rule { name, .. }
        | ItemKind::Condition { name, .. }
        | ItemKind::Claim { name, .. }
        | ItemKind::Compare { name, .. } => Some(name.text.clone()),
        ItemKind::Audit { .. } | ItemKind::Unit { .. } | ItemKind::Error => None,
    }
}

fn error(code: Code, span: Span, message: String) -> Diagnostic {
    Diagnostic::syntax_error(code, span, message, code.explanation())
}

fn unresolved(span: Span, name: &str, expected: &str) -> Diagnostic {
    error(
        Code::UnresolvedName,
        span,
        format!("could not resolve `{name}` as {expected}"),
    )
}

fn declare<K: Ord + AsRef<str>>(
    seen: &mut BTreeMap<K, Span>,
    name: K,
    span: Span,
    diagnostics: &mut Vec<Diagnostic>,
) -> bool {
    match seen.entry(name) {
        Entry::Vacant(entry) => {
            entry.insert(span);
            true
        }
        Entry::Occupied(entry) => {
            let mut diagnostic = error(
                Code::DuplicateDefinition,
                span,
                format!("duplicate definition of `{}`", entry.key().as_ref()),
            );
            diagnostic.secondary.push(Label {
                span: *entry.get(),
                text: "first declared here".into(),
            });
            diagnostics.push(diagnostic);
            false
        }
    }
}

fn check_unique<'a>(names: impl IntoIterator<Item = &'a Ident>, diagnostics: &mut Vec<Diagnostic>) {
    let mut seen = BTreeMap::new();
    for name in names {
        declare(&mut seen, name.text.as_str(), name.span, diagnostics);
    }
}

/// Where library symbols sit in the flat program when that is not under the name they were written with.
#[derive(Debug, Clone, Default)]
pub(crate) struct Names {
    entry_module: Option<String>,
    mixin_groups: BTreeMap<String, String>,
    /// Module-local selective bindings, pointing to the defining module and original export.
    selections: BTreeMap<String, BTreeMap<String, (String, String)>>,
    /// Loaded library symbols: defining module -> original name -> key.
    exports: BTreeMap<String, BTreeMap<String, String>>,
    /// Import closure for qualified names, including selectively imported modules.
    qualified_scopes: BTreeMap<String, BTreeSet<String>>,
    /// Wildcard import closure for unqualified names.
    wildcard_scopes: BTreeMap<String, BTreeSet<String>>,
}

impl Names {
    fn index_import_scopes(&mut self, program: &ResolvedProgram, entry_node: &str) {
        self.entry_module = (entry_node != ENTRY).then(|| entry_node.to_owned());
        for module in program.module_imports.keys() {
            let mut qualified = BTreeSet::new();
            let mut todo = vec![module.as_str()];
            while let Some(module) = todo.pop() {
                if qualified.insert(module.to_owned()) {
                    todo.extend(
                        program
                            .module_imports
                            .get(module)
                            .into_iter()
                            .flatten()
                            .map(|(target, _)| target.as_str()),
                    );
                }
            }
            let owner = if module == entry_node { ENTRY } else { module };
            self.qualified_scopes.insert(owner.to_owned(), qualified);

            let mut wildcard = BTreeSet::new();
            let mut todo = vec![module.as_str()];
            while let Some(module) = todo.pop() {
                if wildcard.insert(module.to_owned()) {
                    todo.extend(
                        program
                            .module_wildcard_imports
                            .get(module)
                            .into_iter()
                            .flatten()
                            .map(String::as_str),
                    );
                }
            }
            self.wildcard_scopes.insert(owner.to_owned(), wildcard);
        }
    }

    pub(crate) fn role_visible(
        &self,
        program: &ResolvedProgram,
        module: &str,
        key: &str,
        qualified: bool,
    ) -> bool {
        let Some((origin, name)) = program.symbol_origins.get(key) else {
            return false;
        };
        if qualified {
            return origin == module || self.can_qualify(module, origin);
        }
        origin == PRELUDE
            || std::iter::once(module)
                .chain(
                    self.wildcard_scopes
                        .get(module)
                        .into_iter()
                        .flatten()
                        .map(String::as_str),
                )
                .any(|visible| {
                    visible == origin
                        || self.selections.get(visible).is_some_and(|aliases| {
                            aliases
                                .values()
                                .any(|(target, export)| target == origin && export == name)
                        })
                })
    }

    pub(crate) fn entry_module(&self) -> Option<&str> {
        self.entry_module.as_deref()
    }

    fn can_qualify(&self, module: &str, target: &str) -> bool {
        target == PRELUDE
            || self
                .qualified_scopes
                .get(module)
                .is_some_and(|scope| scope.contains(target))
    }
}

fn private_key(module: &str, name: &str) -> String {
    format!("{}::{name}", module.replace('.', "::"))
}

#[derive(Default)]
struct Declarations {
    program: ResolvedProgram,
    seen_top: BTreeMap<String, Span>,
    names: Names,
    mixin_grants: BTreeMap<String, Vec<Path>>,
    /// Claims that prove their discharged premise's proposition; their goal is a placeholder until
    /// `attach_claim_discharges` copies the resolved proposition.
    restating: BTreeSet<String>,
    diagnostics: Vec<Diagnostic>,
}

impl Declarations {
    fn collect(&mut self, item: &Item, origin_module: &str, alias: Option<&str>, load: Load) {
        let (orig_name, name_span) = match &item.kind {
            ItemKind::Fit(fit) => (fit.name.text.clone(), fit.name.span),
            ItemKind::Assumption { name, .. }
            | ItemKind::AssumptionBundle { name, .. }
            | ItemKind::Scope { name, .. }
            | ItemKind::Role { name, .. } => (name.dotted(), name.span),
            ItemKind::Release { name, .. }
            | ItemKind::Catalogue { name, .. }
            | ItemKind::Artifact { name, .. }
            | ItemKind::Table { name, .. }
            | ItemKind::Nuisance { name, .. }
            | ItemKind::Convention { name, .. }
            | ItemKind::Bounded { name, .. }
            | ItemKind::Observable { name, .. }
            | ItemKind::Theory { name, .. }
            | ItemKind::Mixin { name, .. }
            | ItemKind::Def(Def { name, .. })
            | ItemKind::Predict { name, .. }
            | ItemKind::Correlated { name, .. }
            | ItemKind::Rule { name, .. }
            | ItemKind::Condition { name, .. }
            | ItemKind::Claim { name, .. }
            | ItemKind::Compare { name, .. } => (name.text.clone(), name.span),
            ItemKind::Audit { .. } | ItemKind::Unit { .. } | ItemKind::Error => return,
        };
        let is_entry = load == Load::Entry;
        let name = alias.map_or_else(|| orig_name.clone(), str::to_string);
        let origin = (origin_module.to_string(), orig_name);
        let loaded = |program: &ResolvedProgram, key: &str| {
            !is_entry && program.symbol_origins.get(key) == Some(&origin)
        };
        let exported = self
            .names
            .exports
            .get(origin_module)
            .is_some_and(|own| own.contains_key(&origin.1));
        // Diamond import of the exact same canonical symbol from the same module is idempotent.
        if loaded(&self.program, &name)
            || (matches!(load, Load::Dependency | Load::Candidate) && exported)
        {
            return;
        }
        let name = if load == Load::Candidate
            || (!matches!(load, Load::Entry | Load::Selected { .. })
                && self.seen_top.contains_key(&name))
        {
            private_key(origin_module, &name)
        } else {
            name
        };
        if loaded(&self.program, &name) {
            return;
        }
        let declared_at = match load {
            Load::Selected { at } => at,
            _ => name_span,
        };
        let is_first = declare(
            &mut self.seen_top,
            name.clone(),
            declared_at,
            &mut self.diagnostics,
        );
        if let ItemKind::Scope { entries, .. } = &item.kind {
            self.collect_open_obligations(&name, entries, origin_module, load);
        }
        if !is_first {
            return;
        }
        if !is_entry {
            // The symbol's own name or hidden key outranks an alias of it.
            let own = self.names.exports.entry(origin.0.clone()).or_default();
            if alias.is_none() || !own.contains_key(&origin.1) {
                own.insert(origin.1.clone(), name.clone());
            }
        }
        self.program.symbol_origins.insert(name.clone(), origin);
        if is_entry
            && matches!(
                item.kind,
                ItemKind::Claim { .. } | ItemKind::Compare { .. } | ItemKind::Fit(_)
            )
        {
            self.program.entry_obligations.insert(name.clone());
        }

        let span = item.span;
        match &item.kind {
            ItemKind::Assumption {
                kind,
                statement,
                states,
                ..
            } => {
                let Some((_, assumption_kind)) =
                    ASSUMPTION_KINDS.iter().find(|(name, _)| *name == kind.text)
                else {
                    if kind.text == "ParameterDomain" {
                        self.diagnostics.push(error(
                            Code::UnknownAssumptionKind,
                            kind.span,
                            "`ParameterDomain` is reserved for the parameter ranges a `compare` tests; declare the range with `at <param> in [lo, hi]`, a theory parameter box or a theory `where` clause instead".to_owned(),
                        ));
                        return;
                    }
                    self.diagnostics.push(
                        error(
                            Code::UnknownAssumptionKind,
                            kind.span,
                            format!("unknown assumption kind `{}`", kind.text),
                        )
                        .with_suggestion(
                            &kind.text,
                            ASSUMPTION_KINDS.iter().map(|(name, _)| *name),
                        ),
                    );
                    return;
                };
                self.program.assumptions.insert(
                    name.clone(),
                    ResolvedAssumption {
                        name,
                        kind: *assumption_kind,
                        discharge: states.as_ref().map(|states| {
                            Box::new(Discharge {
                                states: (**states).clone(),
                                claim: None,
                            })
                        }),
                        statement: statement
                            .as_ref()
                            .map_or_else(String::new, |statement| statement.value.clone()),
                        span,
                        name_span,
                    },
                );
            }
            ItemKind::Catalogue { statement, .. } => {
                self.program
                    .catalogues
                    .insert(name, statement.value.clone());
            }
            ItemKind::Release {
                statement,
                objects,
                covariance,
                ..
            } => {
                self.program.releases.insert(
                    name.clone(),
                    crate::ir::ResolvedRelease {
                        name,
                        statement: statement.value.clone(),
                        objects: objects.clone(),
                        covariance: covariance.clone(),
                        span,
                    },
                );
            }
            ItemKind::Artifact { ty, pins, .. } => {
                self.collect_artifact(name, name_span, span, ty, pins);
            }
            ItemKind::Table { columns, rows, .. } => {
                check_unique(columns, &mut self.diagnostics);
                check_unique(rows.iter().map(|row| &row.label), &mut self.diagnostics);
                self.program.tables.insert(
                    name.clone(),
                    ResolvedTable {
                        name,
                        columns: columns.clone(),
                        rows: rows.clone(),
                        span,
                        name_span,
                    },
                );
            }
            ItemKind::Nuisance {
                ty,
                prior,
                assuming,
                ..
            } => {
                self.program.nuisances.insert(
                    name.clone(),
                    ResolvedNuisance {
                        name,
                        ty: ty.clone(),
                        prior: prior.clone(),
                        assuming: assuming.clone(),
                        span,
                        name_span,
                    },
                );
            }
            ItemKind::Convention {
                ty,
                value,
                authority,
                ..
            } => {
                self.program.conventions.insert(
                    name.clone(),
                    ResolvedConvention {
                        name,
                        ty: ty.clone(),
                        value: value.clone(),
                        authority: authority.as_ref().map(|text| text.value.clone()),
                        span,
                        name_span,
                    },
                );
            }
            ItemKind::Bounded {
                name: written,
                bound,
                assuming,
            } => {
                self.program.bounded.insert(
                    name.clone(),
                    ResolvedBounded {
                        name: if load == Load::Candidate {
                            written.text.clone()
                        } else {
                            name
                        },
                        bound: bound.clone(),
                        assuming: assuming.clone(),
                        span,
                        name_span,
                    },
                );
            }
            ItemKind::Observable {
                layer, ty, stages, ..
            } => {
                self.program.observables.insert(
                    name.clone(),
                    ResolvedObservable {
                        name,
                        layer: *layer,
                        ty: ty.clone(),
                        stages: stages.clone(),
                        span,
                        name_span,
                    },
                );
            }
            ItemKind::Role {
                coordinates,
                ty,
                doc,
                ..
            } => {
                self.program.roles.insert(
                    name.clone(),
                    ResolvedRole {
                        name,
                        coordinates: coordinates.clone(),
                        ty: ty.clone(),
                        doc: doc.as_ref().map_or_else(String::new, |d| d.value.clone()),
                        span,
                        name_span,
                    },
                );
            }
            ItemKind::AssumptionBundle { assumptions, .. } => {
                self.program
                    .assumption_bundles
                    .insert(name, assumptions.clone());
            }
            ItemKind::Mixin { members, .. } => {
                for member in members {
                    if let Member::Param(Param {
                        name,
                        axis: Some(_),
                        ..
                    }) = &member.node
                    {
                        self.diagnostics.push(Diagnostic::syntax_error(
                            Code::InvalidBackendRange,
                            name.span,
                            format!("mixin member `{}` binds a multipole range", name.text),
                            "declare the multipole range binding in the theory itself",
                        ));
                    }
                }
                self.program.mixins.insert(name, item.clone());
            }
            ItemKind::Theory {
                extends,
                variant,
                without,
                members,
                ..
            } => {
                let mut theory = self.collect_theory(name, name_span, span, members);
                theory.extends = extends
                    .as_ref()
                    .map(|parent| (parent.dotted(), parent.span));
                theory.variant = *variant;
                theory.without = without.clone();
                self.program.theories.insert(theory.name.clone(), theory);
            }
            ItemKind::Def(def) => {
                check_unique(
                    def.params.iter().map(|param| &param.name),
                    &mut self.diagnostics,
                );
                self.program.defs.insert(
                    name,
                    ResolvedDef {
                        def: def.clone(),
                        span,
                    },
                );
            }
            ItemKind::Predict {
                theory,
                targets,
                grants,
                arms,
                ..
            } => {
                self.program.bridges.insert(
                    name.clone(),
                    ResolvedBridge {
                        name,
                        theory: theory.dotted(),
                        theory_span: theory.span,
                        mixin: None,
                        targets: targets.clone(),
                        grants: grants.as_ref().map_or_else(Vec::new, |g| g.node.clone()),
                        arms: arms.clone(),
                        span,
                        name_span,
                    },
                );
            }
            ItemKind::Fit(fit) => {
                let mut decl = fit.as_ref().clone();
                decl.name.text = name.clone();
                self.program.fits.insert(name, ResolvedFit { decl, span });
            }
            ItemKind::Correlated {
                pair,
                cov,
                assuming,
                ..
            } => {
                self.program.correlations.insert(
                    name,
                    ResolvedCorrelation {
                        pair: pair.clone(),
                        cov: cov.clone(),
                        assuming: assuming.clone(),
                    },
                );
            }
            ItemKind::Rule {
                inputs,
                targets,
                requires,
                grants,
                valid_when,
                arms,
                ..
            } => {
                self.program.reductions.insert(
                    name.clone(),
                    ResolvedReduction {
                        name,
                        inputs: inputs.clone(),
                        requires: requires.as_ref().map_or_else(Vec::new, |r| r.node.clone()),
                        valid_when: valid_when.clone(),
                        targets: targets.clone(),
                        grants: grants.as_ref().map_or_else(Vec::new, |g| g.node.clone()),
                        arms: arms.clone(),
                        span,
                        name_span,
                    },
                );
            }
            ItemKind::Condition { params, body, .. } => {
                check_unique(
                    params.iter().map(|param| &param.name),
                    &mut self.diagnostics,
                );
                self.program.conditions.insert(
                    name.clone(),
                    ResolvedCondition {
                        name,
                        params: params.clone(),
                        body: body.clone(),
                        span,
                        name_span,
                    },
                );
            }
            ItemKind::Claim {
                goal,
                discharges,
                judges,
                method,
                ..
            } => {
                let goal = goal.clone().unwrap_or_else(|| {
                    self.restating.insert(name.clone());
                    Goal::Prop(Prop::Holds(Expr {
                        kind: ExprKind::Number(Decimal {
                            scientific: None,
                            digits: "1".into(),
                            exp10: 0,
                        }),
                        span: name_span,
                    }))
                });
                self.program.claims.insert(
                    name.clone(),
                    ResolvedClaim {
                        name,
                        goal,
                        discharges: discharges.to_vec(),
                        judges: judges.clone(),
                        method: methods::collect(method.as_ref(), name_span),
                        span,
                        name_span,
                    },
                );
            }
            ItemKind::Compare {
                observed,
                model,
                judges,
                method,
                ..
            } => {
                self.program.compares.insert(
                    name.clone(),
                    ResolvedCompare {
                        scope_alpha: None,
                        name,
                        observed: observed.clone(),
                        model: model.clone(),
                        judges: judges.clone(),
                        method: methods::collect(method.as_ref(), name_span),
                        span,
                        name_span,
                    },
                );
            }
            ItemKind::Scope { entries, .. } => {
                self.program.scopes.insert(
                    name.clone(),
                    ResolvedScope {
                        name,
                        entries: entries.clone(),
                        span,
                        name_span,
                    },
                );
            }
            ItemKind::Audit { .. } | ItemKind::Unit { .. } | ItemKind::Error => {}
        }
    }

    fn collect_artifact(
        &mut self,
        name: String,
        name_span: Span,
        span: Span,
        ty: &Type,
        pins: &[Spanned<Pin>],
    ) {
        let kind = match ty {
            Type::Named { name, .. } => match name.text.as_str() {
                "Axes" => ArtifactKind::Axes,
                "Table" => ArtifactKind::Table,
                "Matrix" => ArtifactKind::Matrix,
                "FITS" => ArtifactKind::Fits,
                "CSV" => ArtifactKind::Csv,
                _ => {
                    self.diagnostics
                        .push(unresolved(name.span, &name.text, "an artifact type"));
                    return;
                }
            },
            Type::Unit(unit) => {
                self.diagnostics.push(error(
                    Code::UnresolvedName,
                    unit.span,
                    "expected an artifact type".into(),
                ));
                return;
            }
        };
        let options = match crate::ir::ArtifactOptions::from_pins(kind, pins) {
            Ok(c) => c,
            Err(e) => {
                self.diagnostics
                    .push(error(Code::InvalidDataArtifact, span, e));
                return;
            }
        };
        let provenance = match crate::ast::artifact_provenance(pins) {
            Ok(provenance) => provenance,
            Err(message) => {
                self.diagnostics
                    .push(error(Code::InvalidDataArtifact, span, message));
                return;
            }
        };
        let mut artifact = ResolvedArtifact {
            provenance,
            options,
            name: name.clone(),
            kind,
            ty: ty.clone(),
            pins: pins.to_vec(),
            from: None,
            axes: Vec::new(),
            release: None,
            rows: None,
            includes: Vec::new(),
            span,
            name_span,
        };
        for pin in pins {
            match &pin.node {
                Pin::Coordinates(_)
                | Pin::Producer(_)
                | Pin::Input(_)
                | Pin::Delimiter(_)
                | Pin::Layout(_)
                | Pin::Labels(_)
                | Pin::Objects(_)
                | Pin::Hdu(_) => {}
                Pin::Release(path) => artifact.release = Some(path.clone()),
                Pin::From(value) => artifact.from = Some((value.clone(), pin.span)),
                Pin::Axes(path) => artifact.axes = path.clone(),
                Pin::Rows(count) => artifact.rows = Some((*count, pin.span)),
                Pin::Includes(paths) => artifact.includes.extend_from_slice(paths),
            }
        }
        self.program.artifacts.insert(name, artifact);
    }

    fn collect_theory(
        &mut self,
        name: String,
        name_span: Span,
        span: Span,
        members: &[Spanned<Member>],
    ) -> ResolvedTheory {
        let mut theory = ResolvedTheory {
            name: name.clone(),
            extends: None,
            variant: false,
            relaxations: Vec::new(),
            relaxed: BTreeSet::new(),
            includes: Vec::new(),
            without: Vec::new(),
            params: Vec::new(),
            grants: Vec::new(),
            declared_grants: Vec::new(),
            defs: BTreeMap::new(),
            constraints: Vec::new(),
            origins: BTreeMap::new(),
            member_mixins: BTreeMap::new(),
            overridden_mixin_members: BTreeMap::new(),
            span,
            name_span,
        };
        let lowered;
        let members = if members
            .iter()
            .any(|m| matches!(&m.node, Member::Param(p) if p.axis.is_some()))
        {
            let mut copy = members.to_vec();
            crate::lower::backend_ranges(&mut copy, &mut self.diagnostics);
            lowered = copy;
            &lowered
        } else {
            members
        };
        let mut seen = BTreeMap::new();
        for member in members {
            match &member.node {
                Member::Param(param) => {
                    if declare(
                        &mut seen,
                        param.name.text.as_str(),
                        param.name.span,
                        &mut self.diagnostics,
                    ) {
                        theory.params.push(param.clone());
                    }
                }
                Member::Assume(paths) => theory.grants.extend_from_slice(paths),
                Member::Relax(paths) => theory.relaxations.extend_from_slice(paths),
                Member::Include(path) => theory.includes.push(path.clone()),
                Member::Where(expr) => theory.constraints.push(TheoryConstraint {
                    predicate: (**expr).clone(),
                    origin: name.clone(),
                    ordinal: theory.constraints.len() + 1,
                }),
                Member::Def(def) => {
                    if declare(
                        &mut seen,
                        def.name.text.as_str(),
                        def.name.span,
                        &mut self.diagnostics,
                    ) {
                        check_unique(
                            def.params.iter().map(|param| &param.name),
                            &mut self.diagnostics,
                        );
                        theory.defs.insert(def.name.text.clone(), def.clone());
                    }
                }
            }
        }
        theory
    }

    fn collect_open_obligations(
        &mut self,
        scope: &str,
        entries: &[Spanned<ScopeEntry>],
        origin_module: &str,
        load: Load,
    ) {
        for entry in entries {
            if let ScopeEntry::Open { name, phenomenon } = &entry.node {
                let dotted = name.dotted();
                let key = if load == Load::Candidate
                    || (!matches!(load, Load::Entry | Load::Selected { .. })
                        && self.seen_top.contains_key(&dotted))
                {
                    private_key(origin_module, &dotted)
                } else {
                    dotted.clone()
                };
                if declare(
                    &mut self.seen_top,
                    key.clone(),
                    name.span,
                    &mut self.diagnostics,
                ) {
                    if load == Load::Entry {
                        self.program.entry_obligations.insert(key.clone());
                    }
                    if load != Load::Entry {
                        self.names
                            .exports
                            .entry(origin_module.to_string())
                            .or_default()
                            .entry(dotted)
                            .or_insert_with(|| key.clone());
                    }
                    self.program.open_obligations.insert(
                        key.clone(),
                        ResolvedOpen {
                            name: key,
                            scope: scope.into(),
                            phenomenon: phenomenon.value.clone(),
                            span: entry.span,
                        },
                    );
                }
            }
        }
    }
}

#[derive(Clone, Copy)]
enum BindingKind {
    ArtifactRow,
    InlineRow,
    Coordinate,
    Alias,
    VariantParam,
    Value,
    Function,
    Theory,
    MemberValue,
    MemberCoordinate,
    MemberTheory,
    MemberFunction,
    /// A theory def: unlike a binder or parameter, a role in scope of an arm takes its name.
    Member,
}

impl BindingKind {
    fn is_callable(self) -> bool {
        matches!(
            self,
            Self::Function
                | Self::MemberFunction
                | Self::Theory
                | Self::MemberTheory
                | Self::Member
                | Self::VariantParam
        )
    }
}

type Locals<'a> = BTreeMap<&'a str, BindingKind>;

fn bind_params<'a>(locals: &mut Locals<'a>, params: &'a [Param]) {
    for param in params {
        let kind = match &param.ty {
            Type::Named { name, .. } if name.text == "Theory" => BindingKind::Theory,
            Type::Named { name, .. } if name.text == "Function" => BindingKind::Function,
            Type::Unit(_) => BindingKind::Coordinate,
            Type::Named { name, .. } if name.text == "Dimensionless" => BindingKind::Coordinate,
            _ => BindingKind::Value,
        };
        locals.insert(&param.name.text, kind);
    }
}

/// Roles an arm body may read: its bridge's targets, or its reduction's inputs and targets.
#[derive(Default)]
struct ArmRoles {
    /// Canonical key by full role name as declared or written in the defining source.
    by_name: BTreeMap<String, String>,
    /// Canonical key by leaf segment; `None` when two roles in scope share the leaf.
    by_leaf: BTreeMap<String, Option<String>>,
}

impl ArmRoles {
    fn add(&mut self, key: &str, declared: Option<String>, written: &Path) {
        let written = written.dotted();
        for name in declared.into_iter().chain([written.clone()]) {
            self.by_name.insert(name, key.to_string());
        }
        match self.by_leaf.entry(role_leaf(&written).to_string()) {
            Entry::Vacant(slot) => {
                slot.insert(Some(key.to_string()));
            }
            Entry::Occupied(mut slot) => {
                if slot.get().as_deref() != Some(key) {
                    slot.insert(None);
                }
            }
        }
    }

    /// The role a path names, or `Err` when its leaf is shared by several roles in scope.
    fn find(&self, path: &Path) -> Option<Result<&str, ()>> {
        if let [leaf] = path.segments.as_slice()
            && !leaf.text.contains('.')
            && let Some(hit) = self.by_leaf.get(&leaf.text)
        {
            return Some(hit.as_deref().ok_or(()));
        }
        self.by_name.get(&path.dotted()).map(|key| Ok(key.as_str()))
    }
}

#[derive(Clone, Copy)]
enum Reference {
    Assumption,
    RelaxedAssumption,
    Mixin,
    Role,
    Catalogue,
    Release,
    Artifact,
    AxesArtifact,
    Table,
    Indexable,
    SharedSystematic,
    BoundedSystematic,
    Observable,
    Theory,
    Scope,
    Obligation,
    Lineage,
}

impl Reference {
    fn description(self) -> &'static str {
        match self {
            Self::Assumption | Self::RelaxedAssumption => "an assumption or assumption bundle",
            Self::Mixin => "a mixin",
            Self::Role => "a declared role",
            Self::Catalogue => "a catalogue",
            Self::Release => "a release",
            Self::Artifact => "an artifact",
            Self::AxesArtifact => "an Axes artifact",
            Self::Table => "a table",
            Self::Indexable => "an artifact or table",
            Self::SharedSystematic => "a nuisance or bounded systematic",
            Self::BoundedSystematic => "a bounded systematic",
            Self::Observable => "an observable",
            Self::Theory => "a theory",
            Self::Scope => "a scope",
            Self::Obligation => "a claim, comparison, or open obligation",
            Self::Lineage => "a declared input or a `benchmark.*` tag",
        }
    }

    fn is_declared(self, program: &ResolvedProgram, name: &str) -> bool {
        match self {
            Self::Assumption | Self::RelaxedAssumption => {
                program.assumptions.contains_key(name)
                    || program.assumption_bundles.contains_key(name)
            }
            Self::Mixin => program.mixins.contains_key(name),
            Self::Role => program.roles.contains_key(name),
            Self::Catalogue => program.catalogues.contains_key(name),
            Self::Release => program.releases.contains_key(name),
            Self::Artifact => program.artifacts.contains_key(name),
            Self::AxesArtifact => program
                .artifacts
                .get(name)
                .is_some_and(|artifact| artifact.kind == ArtifactKind::Axes),
            Self::Table => program.tables.contains_key(name),
            Self::Indexable => {
                program.artifacts.contains_key(name) || program.tables.contains_key(name)
            }
            Self::SharedSystematic => {
                program.nuisances.contains_key(name) || program.bounded.contains_key(name)
            }
            Self::BoundedSystematic => program.bounded.contains_key(name),
            Self::Observable => {
                program.observables.contains_key(name) || program.fit_target(name).is_some()
            }
            Self::Theory => program.theories.contains_key(name),
            Self::Scope => program.scopes.contains_key(name),
            Self::Obligation => {
                program.fits.contains_key(name)
                    || program.claims.contains_key(name)
                    || program.compares.contains_key(name)
                    || program.open_obligations.contains_key(name)
            }
            Self::Lineage => {
                program.releases.contains_key(name)
                    || program.observables.contains_key(name)
                    || program.claims.contains_key(name)
                    || program.compares.contains_key(name)
                    || program.artifacts.contains_key(name)
                    || program.theories.contains_key(name)
                    || program.bridges.contains_key(name)
                    || program.reductions.contains_key(name)
                    || program.defs.contains_key(name)
                    || program.conventions.contains_key(name)
                    || program.nuisances.contains_key(name)
                    || program.bounded.contains_key(name)
            }
        }
    }
}

/// Item key -> span of a reference in that item -> the key, and member, it denotes there.
#[derive(Debug)]
struct Rewrite {
    segments: Vec<String>,
    declaration: bool,
}

type Rewrites = BTreeMap<String, BTreeMap<Span, Rewrite>>;

/// Where an expression stands, for the names only that position admits.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Position {
    Plain,
    VectorValue,
    /// A `select mask covariate` predicate, whose bare names are covariate columns.
    MaskCovariate {
        vector: bool,
    },
    /// A noise model, which may name a bounded systematic.
    Noise,
}

struct Resolver<'a> {
    program: &'a ResolvedProgram,
    names: &'a Names,
    diagnostics: &'a mut Vec<Diagnostic>,
    rewrites: Rewrites,
    references: Option<&'a mut References>,
    reads: Option<&'a mut empirical::Reads>,
    /// The item being checked and the module that declares it.
    item: &'a str,
    module: &'a str,
    /// The roles in scope while an arm body is checked.
    arm_roles: Option<ArmRoles>,
    mixin_context: Option<(&'a ResolvedTheory, &'a str, Span)>,
}

impl<'a> Resolver<'a> {
    fn new(
        program: &'a ResolvedProgram,
        names: &'a Names,
        diagnostics: &'a mut Vec<Diagnostic>,
    ) -> Self {
        Self {
            program,
            names,
            diagnostics,
            rewrites: Rewrites::new(),
            references: None,
            reads: None,
            item: "",
            module: ENTRY,
            arm_roles: None,
            mixin_context: None,
        }
    }

    fn enter(&mut self, key: &'a str) {
        self.item = key;
        self.module = self.module_of(key);
        self.mixin_context = None;
    }

    fn enter_member(&mut self, theory: &'a ResolvedTheory, name: &str) {
        self.enter(&theory.name);
        if let Some(mixin) = theory.member_mixins.get(name) {
            self.module = self.module_of(&mixin.mixin);
            self.mixin_context = Some((theory, &mixin.mixin, mixin.site));
        }
    }

    fn module_of(&self, key: &str) -> &'a str {
        self.program
            .symbol_origins
            .get(key)
            .map_or(ENTRY, |(module, _)| module.as_str())
    }

    fn check_program(mut self, witness: &BTreeMap<String, Expr>) -> Rewrites {
        let program = self.program;
        let global = Locals::new();
        for (key, role) in &program.roles {
            self.enter(key);
            self.coordinates(&role.coordinates);
            if role_type_dim(&self.program.units, &role.ty).is_none() {
                let (span, text) = match &role.ty {
                    Type::Named { name, span, .. } => (*span, name.text.clone()),
                    Type::Unit(unit) => (unit.span, "this unit".to_string()),
                };
                self.diagnostics
                    .push(unresolved(span, &text, "a unit or `Dimensionless`"));
            }
        }
        for (key, f) in &program.fits {
            self.enter(key);
            let f = &f.decl;
            self.require_all(&f.observed, Reference::Observable);
            self.require(
                &f.model,
                if f.linear {
                    Reference::Artifact
                } else {
                    Reference::Theory
                },
            );
            let locals = Locals::from([
                (f.parameter_name(), BindingKind::Value),
                ("chi2", BindingKind::Value),
                ("dof", BindingKind::Value),
            ]);
            if let Some(e) = &f.offset {
                self.expr(e, &global, Position::Plain);
            }
            let mut labels = BTreeMap::new();
            for clause in &f.clauses {
                match &clause.node {
                    FitClause::Pin(_, p) => {
                        self.require(p, Reference::Observable);
                    }
                    FitClause::Projected {
                        basis, rounding, ..
                    } => {
                        self.require(basis, Reference::Artifact);
                        if let Some(bound) = rounding {
                            self.expr(bound, &global, Position::Plain);
                        }
                    }
                    FitClause::Free(_, Some((lo, hi))) | FitClause::Valid(_, (lo, hi)) => {
                        self.expr(lo, &global, Position::Plain);
                        self.expr(hi, &global, Position::Plain);
                    }
                    FitClause::Defect(bound) => self.expr(bound, &global, Position::Plain),
                    FitClause::Free(_, None) => {}
                    FitClause::Emit(items) => {
                        for e in items {
                            declare(
                                &mut labels,
                                e.label.text.clone(),
                                e.label.span,
                                self.diagnostics,
                            );
                            self.role(&e.role);
                            self.expr(&e.expr, &locals, Position::Plain);
                        }
                    }
                    FitClause::View(id, items) => {
                        declare(&mut labels, id.text.clone(), id.span, self.diagnostics);
                        check_unique(items.iter(), self.diagnostics);
                        for i in items {
                            if !f.emissions().any(|e| e.label.text == i.text) {
                                self.diagnostics.push(unresolved(
                                    i.span,
                                    &i.text,
                                    "an emitted label",
                                ));
                            }
                        }
                    }
                }
            }
            for j in &f.judges {
                if let Judge::Accept(e) = &j.node {
                    self.expr(e, &locals, Position::Plain)
                } else {
                    self.judges(std::slice::from_ref(j), None)
                }
            }
        }
        for (key, c) in &program.correlations {
            self.enter(key);
            self.require_all(&c.pair, Reference::Observable);
            self.require_all(&c.assuming, Reference::Assumption);
            self.expr(&c.cov, &global, Position::Plain);
        }
        for (key, release) in &program.releases {
            self.enter(key);
            if let Some(o) = &release.objects {
                self.require(o, Reference::Catalogue);
            }
            if let Some(c) = &release.covariance {
                self.require(c, Reference::Artifact);
            }
        }
        for (key, artifact) in &program.artifacts {
            self.enter(key);
            self.coordinates(artifact.coordinates());
            if artifact.is_typed_table()
                && let Type::Named { args, .. } = &artifact.ty
            {
                self.table_column_units(args);
            }
            if let Some(r) = &artifact.release {
                self.require(r, Reference::Release);
            }
            for axes in &artifact.axes {
                self.require(axes, Reference::AxesArtifact);
            }
            self.require_all(&artifact.includes, Reference::SharedSystematic);
            for inc in &artifact.includes {
                if self
                    .denoted(self.module, &inc.dotted(), &|p, k| {
                        p.bounded.contains_key(k)
                    })
                    .is_some()
                {
                    self.diagnostics.push(error(
                        Code::BoundedInCovariance,
                        inc.span,
                        format!(
                            "statistical covariance includes bounded systematic `{}`",
                            inc.dotted()
                        ),
                    ));
                }
            }
        }
        for (key, table) in &program.tables {
            self.enter(key);
            for cell in table.rows.iter().flat_map(|row| &row.cells) {
                self.expr(cell, &global, Position::Plain);
            }
        }
        for (key, nuisance) in &program.nuisances {
            self.enter(key);
            self.ty(&nuisance.ty);
            self.expr(&nuisance.prior, &global, Position::Plain);
            self.require_all(&nuisance.assuming, Reference::Assumption);
        }
        for (key, convention) in &program.conventions {
            self.enter(key);
            self.ty(&convention.ty);
            self.expr(&convention.value, &global, Position::Plain);
        }
        for (key, bounded) in &program.bounded {
            self.enter(key);
            let locals = Locals::from([
                ("delta", BindingKind::Value),
                (bounded.name.as_str(), BindingKind::Value),
            ]);
            self.expr(&bounded.bound, &locals, Position::Plain);
            self.require_all(&bounded.assuming, Reference::Assumption);
        }
        for (key, observable) in &program.observables {
            self.enter(key);
            self.observable(observable);
        }
        for (key, item) in &program.mixins {
            self.enter(key);
            self.mixin_template(item);
        }
        for (key, theory) in &program.theories {
            self.enter(key);
            if let Some((parent, span)) = &theory.extends {
                self.require_name(parent, *span, Reference::Theory);
            }
            self.require_all(&theory.without, Reference::Assumption);
            self.require_all(&theory.grants, Reference::Assumption);
            self.require_all(&theory.relaxations, Reference::RelaxedAssumption);
            let locals = self.theory_locals(theory);
            for param in &theory.params {
                self.enter_member(theory, &param.name.text);
                self.param_types(std::slice::from_ref(param));
                if let Some((lo, hi)) = &param.bounds {
                    self.expr(lo, &global, Position::Plain);
                    self.expr(hi, &global, Position::Plain);
                }
            }
            for constraint in &theory.constraints {
                self.enter(&theory.name);
                self.expr(&constraint.predicate, &locals, Position::Plain);
            }
            for (name, def) in &theory.defs {
                self.enter_member(theory, name);
                self.def(def, &locals);
            }
            for (mixin, param) in theory
                .overridden_mixin_members
                .values()
                .filter_map(|member| Some((&member.mixin, member.parameter.as_ref()?)))
            {
                self.module = self.module_of(mixin);
                self.item = &param.key;
                let param = &param.param;
                self.param_types(std::slice::from_ref(param));
                if let Some((lo, hi)) = &param.bounds {
                    self.expr(lo, &global, Position::Plain);
                    self.expr(hi, &global, Position::Plain);
                }
            }
        }
        for (key, def) in &program.defs {
            self.enter(key);
            self.def(&def.def, &global);
        }
        for (key, bridge) in &program.bridges {
            self.enter(key);
            self.bridge(bridge);
        }
        for (key, reduction) in &program.reductions {
            self.enter(key);
            self.reduction(reduction);
        }
        for (key, condition) in &program.conditions {
            self.enter(key);
            self.param_types(&condition.params);
            let mut locals = Locals::new();
            bind_params(&mut locals, &condition.params);
            self.prop(&condition.body, &locals);
        }
        for (key, a) in &program.assumptions {
            if let Some(d) = &a.discharge {
                self.enter(key);
                self.prop(&d.states, &global);
            }
        }
        for (key, claim) in &program.claims {
            self.enter(key);
            self.require_all(&claim.discharges, Reference::Assumption);
            match &claim.goal {
                Goal::Relation {
                    subject, condition, ..
                } => {
                    self.expr(subject, &global, Position::Plain);
                    self.expr(condition, &global, Position::Plain);
                }
                Goal::Prop(prop) => self.prop(prop, &global),
            }
            self.judges(&claim.judges, None);
        }
        for (key, compare) in &program.compares {
            self.enter(key);
            self.require_all(&compare.observed, Reference::Observable);
            self.expr(&compare.model, &global, Position::Plain);
            self.judges(&compare.judges, Some(compare));
        }
        for (key, scope) in &program.scopes {
            self.enter(key);
            let mut local = BTreeMap::new();
            let mut blocks = BTreeSet::new();
            for entry in &scope.entries {
                let (name, span) = match &entry.node {
                    ScopeEntry::Policy(_) | ScopeEntry::Note { .. } => continue,
                    ScopeEntry::AuditBlock { name, .. } => {
                        if matches!(
                            name.text.as_str(),
                            "global_joint" | "shared_witness" | "q_dmap"
                        ) {
                            self.diagnostics.push(error(
                                Code::DuplicateDefinition,
                                name.span,
                                "this name is reserved for an automatic scope check".into(),
                            ));
                        }
                        blocks.insert(name.text.clone());
                        (name.text.clone(), name.span)
                    }
                    ScopeEntry::Obligation { target, .. } => (target.dotted(), target.span),
                    ScopeEntry::Open { name, .. } => (name.dotted(), name.span),
                };
                declare(&mut local, name, span, self.diagnostics);
            }
            for entry in &scope.entries {
                let after = match &entry.node {
                    ScopeEntry::AuditBlock {
                        observed,
                        accept,
                        replacements,
                        after,
                        ..
                    } => {
                        self.require_all(observed, Reference::Observable);
                        for budget in replacements {
                            self.require_all(&budget.observed, Reference::Observable);
                        }
                        let blocks: Vec<_> = observed
                            .iter()
                            .map(|p| format!("{}.chi2", p.dotted()))
                            .collect();
                        let locals = std::iter::once("chi2")
                            .chain(blocks.iter().map(String::as_str))
                            .map(|s| (s, BindingKind::Value))
                            .collect();
                        for expr in accept.iter().filter(|e| !is_alpha_cut(e)) {
                            let mut alpha = None;
                            visit_names(expr, &mut |path| {
                                if matches!(path.segments.as_slice(), [name] if name.text == "alpha")
                                {
                                    alpha.get_or_insert(path.span);
                                }
                            });
                            if let Some(span) = alpha {
                                self.diagnostics.push(error(
                                    Code::UnexpectedToken,
                                    span,
                                    "calibrated cuts are written `accept chi2 <= alpha` on the block's joint χ²".into(),
                                ));
                            } else {
                                self.expr(expr, &locals, Position::Plain);
                            }
                        }
                        after
                    }
                    ScopeEntry::Obligation { target, after } => {
                        self.require(target, Reference::Obligation);
                        after
                    }
                    ScopeEntry::Policy(policy) => {
                        match policy {
                            ScopePolicy::Baseline(path) => self.require(path, Reference::Theory),
                            ScopePolicy::ShareWitness(paths) => {
                                self.require_all(paths, Reference::Scope)
                            }
                            ScopePolicy::Allow(paths) => {
                                self.require_all(paths, Reference::Assumption)
                            }
                            _ => {}
                        }
                        continue;
                    }
                    ScopeEntry::Open { .. } | ScopeEntry::Note { .. } => continue,
                };
                for dep in after {
                    let name = dep.dotted();
                    if blocks.contains(&name) {
                        self.rewrite(dep.span, vec![scope.block_id(&name)]);
                    } else if !blocks.is_empty() && !local.contains_key(&name) {
                        self.diagnostics.push(unresolved(
                            dep.span,
                            &name,
                            "an obligation in this scope",
                        ));
                    } else {
                        self.require(dep, Reference::Obligation);
                    }
                }
            }
        }
        self.check_witness(witness);
        self.rewrites
    }

    fn check_witness(&mut self, witness: &BTreeMap<String, Expr>) {
        let global = Locals::new();
        self.enter("<witness>");
        for expr in witness.values() {
            self.expr(expr, &global, Position::Plain);
        }
    }

    fn exported_key(&self, owner: &str, name: &str) -> Option<&'a str> {
        self.names.exports.get(owner)?.get(name).map(String::as_str)
    }

    fn own_key(&self, module: &str, written: &str) -> Option<&'a str> {
        if module == ENTRY {
            self.program
                .symbol_origins
                .get_key_value(written)
                .filter(|(_, (owner, _))| owner == ENTRY)
                .map(|(key, _)| key.as_str())
                .or_else(|| {
                    let (key, open) = self.program.open_obligations.get_key_value(written)?;
                    (self.module_of(&open.scope) == ENTRY).then_some(key.as_str())
                })
        } else {
            self.exported_key(module, written)
        }
    }

    fn local_key(&self, module: &str, written: &str) -> Option<&'a str> {
        self.own_key(module, written).or_else(|| {
            let (target, export) = self.names.selections.get(module)?.get(written)?;
            if module == ENTRY
                && let Some((key, (origin, original))) =
                    self.program.symbol_origins.get_key_value(written)
                && origin == target
                && original == export
            {
                return Some(key);
            }
            self.exported_key(target, export)
        })
    }

    fn inherited_import_key(
        &self,
        module: &str,
        written: &str,
    ) -> Result<Option<&'a str>, [&'a str; 2]> {
        let mut bindings = self
            .names
            .wildcard_scopes
            .get(module)
            .into_iter()
            .flatten()
            .filter(|target| target.as_str() != module)
            .filter_map(|target| Some((target.as_str(), self.local_key(target, written)?)));
        let Some((first, key)) = bindings.next() else {
            return Ok(self.exported_key(PRELUDE, written));
        };
        if let Some((second, _)) = bindings.find(|(_, other)| *other != key) {
            return Err([first, second]);
        }
        Ok(Some(key))
    }

    fn ambiguous_import(&self, name: &str, span: Span) -> Option<Diagnostic> {
        if self.direct_binding(self.module, name).is_some() {
            return None;
        }
        let ambiguous = |written| {
            if self.local_key(self.module, written).is_some() {
                return None;
            }
            let [first, second] = self.inherited_import_key(self.module, written).err()?;
            Some(error(
                Code::DuplicateDefinition,
                span,
                format!(
                    "`{written}` is ambiguous between wildcard imports of `{first}` and `{second}`"
                ),
            ))
        };
        ambiguous(name).or_else(|| name.rsplit_once('.').and_then(|(head, _)| ambiguous(head)))
    }

    fn lexical_key(&self, module: &str, written: &str) -> Option<&'a str> {
        self.local_key(module, written)
            .or_else(|| self.inherited_import_key(module, written).ok().flatten())
    }

    /// The key, and member of it, that `module.item` or `module.item.member` names, longest module first.
    fn qualified<'n>(&self, module: &str, name: &'n str) -> Option<(&'a str, Option<&'n str>)> {
        let names = self.names;
        for (split, _) in name.rmatch_indices('.') {
            let target = &name[..split];
            if !names.can_qualify(module, target) {
                continue;
            }
            let owner = if module == ENTRY && names.entry_module.as_deref() == Some(target) {
                ENTRY
            } else {
                target
            };
            let rest = &name[split + 1..];
            if let Some(key) = self.own_key(owner, rest) {
                return Some((key, None));
            }
            if let Some((item, member)) = rest.rsplit_once('.')
                && let Some(key) = self.own_key(owner, item)
            {
                return Some((key, Some(member)));
            }
        }
        None
    }

    fn direct_binding<'n>(
        &self,
        module: &str,
        name: &'n str,
    ) -> Option<(&'a str, Option<&'n str>)> {
        self.local_key(module, name)
            .map(|key| (key, None))
            .or_else(|| self.qualified(module, name))
            .or_else(|| {
                self.inherited_import_key(module, name)
                    .ok()
                    .flatten()
                    .map(|key| (key, None))
            })
    }

    fn prediction_key(&self, module: &str, name: &str) -> Option<&'a str> {
        let p = self.program;
        for (point, _) in name.match_indices('.').rev() {
            let (owner, local) = (&name[..point], &name[point + 1..]);
            let Some(owner) = self
                .direct_binding(module, owner)
                .and_then(|(key, member)| member.is_none().then_some(key))
                .filter(|key| p.theories.contains_key(*key))
            else {
                continue;
            };
            let (origin, original) = p.symbol_origins.get(owner)?;
            let exposed = format!("{owner}.{local}");
            if let Some((key, _)) = p.bridges.get_key_value(&exposed) {
                return Some(key);
            }
            if let Some(key) = self
                .names
                .exports
                .get(origin)
                .and_then(|exports| exports.get(&format!("{original}.{local}")))
                && p.bridges.contains_key(key)
            {
                return Some(key);
            }
            if let Some(key) = self.names.mixin_groups.get(&exposed) {
                return Some(key);
            }
        }
        None
    }

    /// The key of the declaration that `name`, written in `module`, denotes among those `accept` admits.
    fn denoted(
        &self,
        module: &str,
        name: &str,
        accept: &dyn Fn(&ResolvedProgram, &str) -> bool,
    ) -> Option<String> {
        if let Some((key, member)) = self.direct_binding(module, name) {
            let key = member.map_or_else(|| key.to_string(), |member| format!("{key}.{member}"));
            return accept(self.program, &key).then_some(key);
        }
        if let Some(key) = self.prediction_key(module, name)
            && accept(self.program, key)
        {
            return Some(key.to_owned());
        }
        let (base, member) = self.lexical_member(module, name)?;
        let key = format!("{base}.{member}");
        accept(self.program, &key).then_some(key)
    }

    fn lexical_member<'n>(&self, module: &str, name: &'n str) -> Option<(&'a str, &'n str)> {
        let (head, member) = name.rsplit_once('.')?;
        Some((self.lexical_key(module, head)?, member))
    }

    fn denoted_observable(&self, module: &str, name: &str) -> Option<String> {
        let accepts = |p: &ResolvedProgram, key: &str| Reference::Observable.is_declared(p, key);
        if self.direct_binding(module, name).is_none()
            && let Some((key, member)) = self.lexical_member(module, name)
        {
            let emission = format!("{key}.{member}");
            return self
                .program
                .fit_target(&emission)
                .is_some()
                .then_some(emission);
        }
        self.denoted(module, name, &accepts)
    }

    fn resolve_name(
        &mut self,
        name: &str,
        span: Span,
        accept: &dyn Fn(&ResolvedProgram, &str) -> bool,
    ) -> Option<String> {
        let Some(key) = self.denoted(self.module, name, accept) else {
            self.record_lexical_reference(name);
            return None;
        };
        self.record_reference(&key);
        if key != name {
            self.rewrite(span, vec![key.clone()]);
        }
        Some(key)
    }

    fn rewrite(&mut self, span: Span, segments: Vec<String>) {
        self.rewrite_path(span, segments, false);
    }

    fn rewrite_path(&mut self, span: Span, segments: Vec<String>, declaration: bool) {
        if self.references.is_some() {
            return;
        }
        self.rewrites
            .entry(self.item.to_string())
            .or_default()
            .insert(
                span,
                Rewrite {
                    segments,
                    declaration,
                },
            );
    }

    fn record_reference(&mut self, key: &str) {
        if let Some(references) = &mut self.references {
            references
                .entry(self.item.to_owned())
                .or_default()
                .insert(key.to_owned());
        }
    }

    /// Carry a shadowing declaration into final resolution even when it has the wrong kind.
    fn record_lexical_reference(&mut self, written: &str) {
        if self.references.is_some()
            && let Some((key, _)) = self.direct_binding(self.module, written)
        {
            self.record_reference(key);
        }
    }

    fn bridge_theory(&self, bridge: &ResolvedBridge) -> Option<&'a ResolvedTheory> {
        if bridge.mixin.is_some() {
            return self.program.theories.get(&bridge.theory);
        }
        let module = self.module_of(&bridge.name);
        let key = self.denoted(module, &bridge.theory, &|p, key| {
            p.theories.contains_key(key)
        })?;
        self.program.theories.get(&key)
    }

    /// A theory, then the theories it extends, nearest first; an `extends` cycle is cut.
    fn theory_chain(&self, theory: &'a ResolvedTheory) -> Vec<&'a ResolvedTheory> {
        let mut chain = vec![theory];
        while let Some((parent, _)) = &chain[chain.len() - 1].extends {
            let module = self.module_of(&chain[chain.len() - 1].name);
            let next = self
                .denoted(module, parent, &|p, key| p.theories.contains_key(key))
                .and_then(|key| self.program.theories.get(&key));
            match next {
                Some(next) if !chain.iter().any(|t| t.name == next.name) => chain.push(next),
                _ => break,
            }
        }
        chain
    }

    /// Own and inherited parameters and defs; a member replaces an inherited one of the same name.
    fn theory_locals(&self, theory: &'a ResolvedTheory) -> Locals<'a> {
        let mut locals = Locals::new();
        for level in self.theory_chain(theory).into_iter().rev() {
            let replaced: BTreeSet<&str> = level
                .params
                .iter()
                .filter(|param| {
                    level.variant
                        && matches!(
                            locals.get(param.name.text.as_str()),
                            Some(BindingKind::Member | BindingKind::VariantParam)
                        )
                })
                .map(|param| param.name.text.as_str())
                .collect();
            bind_params(&mut locals, &level.params);
            for param in &level.params {
                let kind = locals.get_mut(param.name.text.as_str()).unwrap();
                *kind = match kind {
                    BindingKind::Theory => BindingKind::MemberTheory,
                    BindingKind::Coordinate => BindingKind::MemberCoordinate,
                    BindingKind::Function => BindingKind::MemberFunction,
                    _ => BindingKind::MemberValue,
                };
            }
            for name in replaced {
                locals.insert(name, BindingKind::VariantParam);
            }
            locals.extend(
                level
                    .defs
                    .keys()
                    .map(|name| (name.as_str(), BindingKind::Member)),
            );
        }
        locals
    }

    fn visible_names(&self, accept: &dyn Fn(&ResolvedProgram, &str) -> bool) -> Vec<String> {
        let names = self.names;
        let bare = self
            .program
            .symbol_origins
            .iter()
            .map(|(key, (_, original))| if self.module == ENTRY { key } else { original })
            .filter(|name| !name.contains("::"))
            .chain(
                names
                    .selections
                    .get(self.module)
                    .into_iter()
                    .flat_map(|m| m.keys()),
            )
            .filter(|name| {
                self.lexical_key(self.module, name)
                    .is_some_and(|key| accept(self.program, key))
            });
        let qualified = names
            .exports
            .iter()
            .filter(|(module, _)| names.can_qualify(self.module, module))
            .flat_map(|(module, members)| {
                members
                    .iter()
                    .filter(|(_, key)| accept(self.program, key))
                    .map(move |(name, _)| format!("{module}.{name}"))
            });
        bare.cloned().chain(qualified).collect()
    }

    fn missing_reference(&self, name: &str, span: Span, reference: Reference) -> Diagnostic {
        if let Some(diagnostic) = self.ambiguous_import(name, span) {
            return diagnostic;
        }
        let candidates = self.visible_names(&|program, key| reference.is_declared(program, key));
        unresolved(span, name, reference.description())
            .with_suggestion(name, candidates.iter().map(String::as_str))
    }

    fn missing_expression(&self, path: &Path, locals: &Locals<'_>, call: bool) -> Diagnostic {
        let name = path.dotted();
        let mut candidates = self.visible_names(&|_, key| {
            if call {
                self.is_callable(key)
            } else {
                self.is_value(key)
            }
        });
        if let Some((owner, _)) = name.rsplit_once('.')
            && let Some(key) = self.denoted(self.module, owner, &|p, key| {
                p.theories.contains_key(key)
                    || p.bridges.contains_key(key)
                    || p.tables.contains_key(key)
            })
        {
            if let Some(theory) = self.program.theories.get(&key) {
                for level in self.theory_chain(theory) {
                    candidates.extend(level.defs.keys().map(|def| format!("{owner}.{def}")));
                    candidates.extend(
                        level
                            .params
                            .iter()
                            .map(|param| format!("{owner}.{}", param.name.text)),
                    );
                }
            } else if let Some(bridge) = self.program.bridges.get(&key) {
                candidates.extend(
                    bridge
                        .arms
                        .iter()
                        .map(|arm| format!("{owner}.{}", arm.leaf())),
                );
            } else if let Some(table) = self.program.tables.get(&key) {
                candidates.extend(
                    table
                        .rows
                        .iter()
                        .map(|row| format!("{owner}.{}", row.label.text)),
                );
            }
        }
        let local = locals
            .iter()
            .filter(|(_, kind)| !call || kind.is_callable())
            .map(|(name, _)| *name);
        let roles = self
            .arm_roles
            .iter()
            .flat_map(|roles| roles.by_name.keys().map(String::as_str));
        let prelude = MATH_BUILTINS
            .iter()
            .chain(PRELUDE_FUNCTIONS)
            .chain(PRELUDE_CONSTANTS.iter().filter(|_| !call))
            .copied();
        unresolved(
            path.span,
            &name,
            if call { "a callable name" } else { "a name" },
        )
        .with_suggestion(
            &name,
            local
                .chain(roles)
                .chain(prelude)
                .chain(candidates.iter().map(String::as_str)),
        )
    }

    fn declared_role(&self, module: &str, path: &Path) -> Option<&'a str> {
        let key = self.denoted(module, &path.dotted(), &|p, key| p.roles.contains_key(key))?;
        self.program.canonical_role(&key)
    }

    fn needed_roles(
        &self,
        key: &str,
        reached: &SelectionReach<'a>,
        artifacts: ArtifactLookup<'_>,
    ) -> Vec<(&'a str, &'a str)> {
        if let Some((fit_key, fit, member)) = self.program.fit_target(key) {
            let owner = self.module_of(fit_key);
            let view = fit
                .decl
                .clauses
                .iter()
                .find_map(|clause| match &clause.node {
                    FitClause::View(name, items) if Some(name.text.as_str()) == member => {
                        Some(items)
                    }
                    _ => None,
                });
            return fit
                .decl
                .emissions()
                .filter(|emission| {
                    member.is_none_or(|member| {
                        emission.label.text == member
                            || view.is_some_and(|items| {
                                items.iter().any(|item| item.text == emission.label.text)
                            })
                    })
                })
                .filter_map(|emission| self.declared_role(owner, &emission.role))
                .filter(|role| !reached.provided_roles.contains(role))
                .map(|role| (owner, role))
                .collect();
        }
        let owner = self.module_of(key);
        if let Some(rule) = self.program.reductions.get(key) {
            return rule
                .inputs
                .iter()
                .filter_map(|role| self.declared_role(owner, role))
                .map(|role| (owner, role))
                .collect();
        }
        if let Some(obs) = self.program.observables.get(key)
            && let Type::Named { name, args, .. } = &obs.ty
        {
            let roles = match (name.text.as_str(), args.as_slice()) {
                ("Scalar", [TypeArg::Name(role), ..]) => {
                    self.declared_role(owner, role).into_iter().collect()
                }
                ("Vector", [TypeArg::Name(axis), unit]) => {
                    self.manifest_roles(owner, axis, unit, artifacts)
                }
                _ => Vec::new(),
            };
            return roles
                .into_iter()
                .filter(|role| !reached.provided_roles.contains(role))
                .map(|role| (owner, role))
                .collect();
        }
        Vec::new()
    }

    fn manifest_roles(
        &self,
        owner: &str,
        axis: &Path,
        unit: &TypeArg,
        artifacts: ArtifactLookup<'_>,
    ) -> Vec<&'a str> {
        let Some(key) = self.denoted(owner, &axis.dotted(), &|p, k| {
            Reference::AxesArtifact.is_declared(p, k)
        }) else {
            return Vec::new();
        };
        let artifact = &self.program.artifacts[&key];
        let axis_owner = self.module_of(&key);
        if let Some(names) = artifacts.names(axis_owner, artifact) {
            return names
                .iter()
                .filter_map(|name| {
                    self.program
                        .axes_role_in(name, |role, qualified| {
                            self.names
                                .role_visible(self.program, axis_owner, role, qualified)
                        })
                        .ok()
                })
                .collect();
        }
        // Source-only resolution cannot inspect manifest bytes.
        let dim = type_arg_dim(&self.program.units, unit);
        self.program
            .reductions
            .iter()
            .filter(|(key, _)| self.module_of(key) == owner)
            .flat_map(|(_, rule)| {
                rule.targets
                    .iter()
                    .filter_map(move |role| self.declared_role(owner, role))
            })
            .filter(|role| {
                self.program.roles[*role]
                    .dim(&self.program.units)
                    .compatible(&dim)
            })
            .collect()
    }

    fn coordinates(&mut self, coordinates: &[Coordinate]) {
        check_unique(coordinates.iter().map(|c| &c.name), self.diagnostics);
        let mapped = coordinates.iter().any(|c| c.source.is_some());
        let mut sources = BTreeMap::new();
        for coordinate in coordinates {
            self.role(&coordinate.role);
            let key = coordinate.source_key();
            let span = coordinate
                .source
                .as_ref()
                .map_or(coordinate.name.span, |s| s.span);
            if key.is_empty()
                || key.trim() != key
                || key.contains([',', '='])
                || key.chars().any(char::is_control)
            {
                self.diagnostics.push(error(
                    Code::RoleMismatch,
                    span,
                    format!("invalid axis coordinate label `{key}`"),
                ));
            }
            if mapped {
                declare(&mut sources, key, span, self.diagnostics);
            }
        }
    }

    /// The canonical key of the declared role `path` names, rewriting the reference to it.
    fn role(&mut self, path: &Path) -> Option<String> {
        let name = path.dotted();
        let Some(key) = self.denoted(self.module, &name, &|p, key| p.roles.contains_key(key))
        else {
            self.record_lexical_reference(&name);
            self.diagnostics
                .push(self.missing_reference(&name, path.span, Reference::Role));
            return None;
        };
        self.record_reference(&key);
        // An alias of a library role denotes the role under its own key.
        let key = self
            .program
            .canonical_role(&key)
            .map_or(key.clone(), str::to_string);
        if key != name {
            self.rewrite(path.span, vec![key.clone()]);
        }
        Some(key)
    }

    fn role_list(&mut self, paths: &[Path], scope: &mut ArmRoles) -> Vec<Option<String>> {
        let mut seen = BTreeMap::new();
        paths
            .iter()
            .map(|path| {
                let key = self.role(path)?;
                if !declare(&mut seen, key.clone(), path.span, self.diagnostics) {
                    return None;
                }
                let declared = self.program.symbol_origins.get(&key).map(|o| o.1.clone());
                scope.add(&key, declared, path);
                Some(key)
            })
            .collect()
    }

    fn require(&mut self, path: &Path, reference: Reference) {
        self.require_name(&path.dotted(), path.span, reference);
    }

    fn require_name(&mut self, name: &str, span: Span, reference: Reference) {
        let observable = matches!(reference, Reference::Observable);
        let key = if observable {
            self.denoted_observable(self.module, name)
        } else {
            self.denoted(self.module, name, &|p, key| reference.is_declared(p, key))
        };
        let Some(key) = key else {
            self.record_lexical_reference(name);
            if observable && let Some((key, _)) = self.lexical_member(self.module, name) {
                self.record_reference(key);
            }
            // The variant check reports a missing relaxation with the base's actual grants.
            if !matches!(reference, Reference::RelaxedAssumption) {
                self.diagnostics
                    .push(self.missing_reference(name, span, reference));
            }
            return;
        };
        let owner = match reference {
            Reference::Observable if !self.program.observables.contains_key(&key) => self
                .program
                .fit_target(&key)
                .map_or(key.as_str(), |(fit, _, _)| fit),
            _ => &key,
        };
        self.record_reference(owner);
        if matches!(reference, Reference::Indexable)
            && let Some(reads) = &mut self.reads
        {
            reads.table(self.item, span, &key);
        }
        if owner != key {
            self.record_reference(&key);
        }
        // Grants, requirements and inclusions use the defining declaration's key.
        let key = if matches!(
            reference,
            Reference::Assumption | Reference::RelaxedAssumption | Reference::Mixin
        ) {
            self.program
                .symbol_origins
                .get(&key)
                .and_then(|(module, original)| self.names.exports.get(module)?.get(original))
                .unwrap_or(&key)
        } else {
            &key
        };
        if key != name {
            self.rewrite(span, vec![key.clone()]);
        }
    }

    /// `<premise>.<state>`, a state of the `ode` a stated premise asserts, read where it is cited.
    fn certified_state(&mut self, callee: &Path) -> bool {
        let dotted = callee.dotted();
        let Some((premise, state)) = dotted.rsplit_once('.') else {
            return false;
        };
        let states = |p: &ResolvedProgram, key: &str| {
            p.assumptions
                .get(key)
                .and_then(|a| stated_ode(&a.discharge.as_ref()?.states))
                .is_some_and(|(_, ode)| ode.equations.iter().any(|eq| eq.state.text == state))
        };
        let Some(key) = self.denoted(self.module, premise, &states) else {
            return false;
        };
        self.record_reference(&key);
        let key = self
            .program
            .symbol_origins
            .get(&key)
            .and_then(|(module, original)| self.names.exports.get(module)?.get(original))
            .unwrap_or(&key)
            .clone();
        if key != premise {
            self.rewrite(callee.span, vec![key, state.to_owned()]);
        }
        true
    }

    fn require_all(&mut self, paths: &[Path], reference: Reference) {
        for path in paths {
            self.require(path, reference);
        }
    }

    fn ty(&mut self, ty: &Type) {
        let Type::Named { name, args, .. } = ty else {
            return;
        };
        match name.text.as_str() {
            "Dimensionless" | "Axes" | "Matrix" | "Theory" | "Function" => {}
            "Table" => self.table_column_units(args),
            "Scalar" | "Vector" => {
                match (name.text.as_str(), args.first()) {
                    ("Vector", Some(TypeArg::Name(path))) => {
                        self.require(path, Reference::AxesArtifact);
                    }
                    ("Vector", Some(arg @ (TypeArg::Unit(_) | TypeArg::Scaled(_)))) => {
                        self.diagnostics.push(error(
                            Code::UnresolvedName,
                            arg.span(),
                            "expected the name of an Axes artifact".into(),
                        ))
                    }
                    (_, Some(TypeArg::Name(path))) => {
                        self.role(path);
                    }
                    (_, Some(arg @ (TypeArg::Unit(_) | TypeArg::Scaled(_)))) => {
                        self.diagnostics.push(error(
                            Code::UnresolvedName,
                            arg.span(),
                            "expected the name of a declared role".into(),
                        ))
                    }
                    (_, None) => {}
                }
                if let Some(TypeArg::Name(path)) = args.get(1)
                    && !matches!(path.segments.as_slice(), [unit] if unit.text == "Dimensionless")
                {
                    self.diagnostics
                        .push(unresolved(path.span, &path.dotted(), "a unit"));
                }
            }
            _ => self
                .diagnostics
                .push(unresolved(name.span, &name.text, "a type")),
        }
    }

    fn table_column_units(&mut self, args: &[TypeArg]) {
        for arg in args {
            if let TypeArg::Name(path) = arg
                && path.dotted() != "Dimensionless"
            {
                self.diagnostics.push(unresolved(
                    path.span,
                    &path.dotted(),
                    "a unit or `Dimensionless`",
                ));
            }
        }
    }

    fn param_types(&mut self, params: &[Param]) {
        for param in params {
            self.ty(&param.ty);
        }
    }

    fn def(&mut self, def: &Def, outer: &Locals<'_>) {
        if let Some(fixed) = &def.fixed {
            self.require(&fixed.source, Reference::Observable);
            self.require(&fixed.premise, Reference::Assumption);
        }
        self.param_types(&def.params);
        if let Some(ty) = &def.ty {
            self.ty(ty);
        }
        let mut locals = outer.clone();
        bind_params(&mut locals, &def.params);
        for expr in def.expressions() {
            self.expr(expr, &locals, Position::Plain);
        }
    }

    fn observable(&mut self, observable: &ResolvedObservable) {
        self.ty(&observable.ty);
        let global = Locals::new();
        let noise_locals: Locals<'_> = observable
            .stages
            .iter()
            .filter_map(|stage| match &stage.node {
                Stage::Bounded { name, .. } => Some((name.text.as_str(), BindingKind::Value)),
                _ => None,
            })
            .collect();
        for stage in &observable.stages {
            match &stage.node {
                Stage::Value(value) => {
                    let position = match &observable.ty {
                        Type::Named { name, .. } if name.text == "Vector" => Position::VectorValue,
                        _ => Position::Plain,
                    };
                    self.expr(value, &global, position);
                }
                Stage::Transform { var, body } => {
                    self.expr(
                        body,
                        &Locals::from([(var.text.as_str(), BindingKind::Value)]),
                        Position::Plain,
                    );
                }
                Stage::Shared { nuisance, along } => {
                    self.require(nuisance, Reference::SharedSystematic);
                    self.expr(along, &global, Position::Plain);
                }
                Stage::Bounded { name, bound, along } => {
                    let locals = Locals::from([
                        ("delta", BindingKind::Value),
                        (name.text.as_str(), BindingKind::Value),
                    ]);
                    self.expr(bound, &locals, Position::Plain);
                    self.expr(along, &global, Position::Plain);
                }
                Stage::Noise { model, assuming } => {
                    self.expr(model, &noise_locals, Position::Noise);
                    self.require_all(assuming, Reference::Assumption);
                }
                Stage::Select {
                    mode: SelectMode::ModelCoordinate,
                    predicate,
                } => {
                    let bad = || {
                        error(Code::MethodGoalMismatch, predicate.span,
                        "a model coordinate requires a vector and an equality between a typed table column and a declared model role".into())
                    };
                    if let Some((cell, table, role)) = stage.node.model_coordinate()
                        && matches!(&observable.ty, Type::Named { name, .. } if name.text == "Vector")
                        && self
                            .denoted(self.module, &table.dotted(), &|p, name| {
                                p.artifacts
                                    .get(name)
                                    .is_some_and(ResolvedArtifact::is_typed_table)
                            })
                            .is_some()
                    {
                        self.expr(cell, &global, Position::VectorValue);
                        self.role(role);
                    } else {
                        self.diagnostics.push(bad());
                    }
                }
                Stage::Select {
                    mode: SelectMode::MaskCovariate,
                    predicate,
                } => {
                    let vector =
                        matches!(&observable.ty, Type::Named {name, ..} if name.text == "Vector");
                    self.expr(predicate, &global, Position::MaskCovariate { vector });
                }
                Stage::Select { predicate, .. } => {
                    self.expr(
                        predicate,
                        &Locals::from([("x", BindingKind::Value)]),
                        Position::Plain,
                    );
                }
                Stage::Conditioned {
                    requires,
                    valid_when,
                    ..
                } => {
                    self.require_all(requires, Reference::Assumption);
                    if let Some(predicate) = valid_when {
                        let locals = Locals::from(
                            crate::ast::VALIDITY_LOCALS.map(|name| (name, BindingKind::Value)),
                        );
                        self.expr(predicate, &locals, Position::Plain);
                    }
                }
                Stage::DerivedFrom(paths) => {
                    for path in paths {
                        let opaque =
                            path.segments.len() >= 2 && path.segments[0].text == "benchmark";
                        if !opaque {
                            self.require(path, Reference::Lineage);
                        }
                    }
                }
                Stage::Supersedes { target, unless } => {
                    self.require(target, Reference::Observable);
                    self.require_all(unless, Reference::Assumption);
                }
                Stage::Assuming(paths) | Stage::NoNoise(paths) => {
                    self.require_all(paths, Reference::Assumption)
                }
            }
        }
    }

    fn bridge(&mut self, bridge: &'a ResolvedBridge) {
        let theory = self.bridge_theory(bridge);
        if let Some(mixin) = &bridge.mixin {
            self.module = self.module_of(mixin);
            self.mixin_context = theory.map(|theory| (theory, mixin.as_str(), bridge.span));
        } else {
            self.require_name(&bridge.theory, bridge.theory_span, Reference::Theory);
        }
        self.require_all(&bridge.grants, Reference::Assumption);
        let outer = theory.map_or_else(Locals::new, |theory| self.theory_locals(theory));
        let mut scope = ArmRoles::default();
        let targets = self.role_list(&bridge.targets, &mut scope);
        let owner = format!("prediction `{}`", bridge.name);
        self.arms(
            &bridge.arms,
            &bridge.targets,
            &targets,
            scope,
            &outer,
            &owner,
        );
    }

    fn mixin_template(&mut self, item: &'a Item) {
        let ItemKind::Mixin {
            members,
            predictions,
            ..
        } = &item.kind
        else {
            unreachable!();
        };
        for member in members {
            match &member.node {
                Member::Param(param) => self.param_types(std::slice::from_ref(param)),
                Member::Def(def) => {
                    self.param_types(&def.params);
                    if let Some(ty) = &def.ty {
                        self.ty(ty);
                    }
                }
                _ => {}
            }
        }
        for prediction in predictions {
            let ItemKind::Predict {
                targets,
                grants,
                arms,
                ..
            } = &prediction.kind
            else {
                unreachable!();
            };
            self.require_all(targets, Reference::Role);
            for arm in arms {
                self.require(&arm.label, Reference::Role);
            }
            if let Some(grants) = grants {
                self.require_all(&grants.node, Reference::Assumption);
            }
        }
        if self.references.is_some() {
            // Bodies resolve in each host, so a selection carries every declaration they could read.
            let mut written = BTreeSet::new();
            let mut read = |expr: &'a Expr| {
                visit_names(expr, &mut |path| {
                    written.insert(path.dotted());
                });
            };
            for member in members {
                match &member.node {
                    Member::Param(Param {
                        bounds: Some((lo, hi)),
                        ..
                    }) => {
                        read(lo);
                        read(hi);
                    }
                    Member::Def(def) => read(&def.body),
                    _ => {}
                }
            }
            for prediction in predictions {
                if let ItemKind::Predict { arms, .. } = &prediction.kind {
                    arms.iter().for_each(|arm| read(&arm.body));
                }
            }
            for name in &written {
                let prefixes = name
                    .match_indices('.')
                    .map(|(split, _)| &name[..split])
                    .chain([name.as_str()]);
                for prefix in prefixes {
                    if let Some((key, _)) = self.direct_binding(self.module, prefix) {
                        self.record_reference(key);
                    }
                }
            }
        }
    }

    fn reduction(&mut self, reduction: &'a ResolvedReduction) {
        self.require_all(&reduction.requires, Reference::Assumption);
        self.require_all(&reduction.grants, Reference::Assumption);
        let mut scope = ArmRoles::default();
        self.role_list(&reduction.inputs, &mut scope);
        self.arm_roles = Some(scope);
        for predicate in &reduction.valid_when {
            self.expr(predicate, &Locals::new(), Position::Plain);
        }
        let mut scope = self.arm_roles.take().unwrap();
        let targets = self.role_list(&reduction.targets, &mut scope);
        let owner = format!("rule `{}`", reduction.name);
        let none = Locals::new();
        self.arms(
            &reduction.arms,
            &reduction.targets,
            &targets,
            scope,
            &none,
            &owner,
        );
    }

    /// Every arm produces one target role and every target role has one arm; bodies read `scope`.
    fn arms(
        &mut self,
        arms: &'a [Arm],
        target_paths: &[Path],
        targets: &[Option<String>],
        scope: ArmRoles,
        outer: &Locals<'a>,
        owner: &str,
    ) {
        let mut labels = ArmRoles::default();
        for (path, key) in target_paths.iter().zip(targets) {
            if let Some(key) = key {
                let declared = self.program.symbol_origins.get(key).map(|o| o.1.clone());
                labels.add(key, declared, path);
            }
        }
        let mut seen = BTreeMap::new();
        for arm in arms {
            let label = arm.label.dotted();
            match labels.find(&arm.label).map(|hit| hit.map(str::to_string)) {
                Some(Ok(key)) => {
                    declare(&mut seen, key.clone(), arm.label.span, self.diagnostics);
                    if key != label {
                        self.rewrite(arm.label.span, vec![key]);
                    }
                }
                Some(Err(())) => self.diagnostics.push(unresolved(
                    arm.label.span,
                    &label,
                    "one target role (several share this leaf, so write the full role path)",
                )),
                None if self
                    .denoted(self.module, &label, &|p, key| p.roles.contains_key(key))
                    .is_some() =>
                {
                    self.diagnostics.push(
                        error(
                            Code::RoleMismatch,
                            arm.label.span,
                            format!(
                                "arm declares role `{label}`, but {owner} targets {}",
                                target_paths
                                    .iter()
                                    .map(|p| format!("`{}`", p.dotted()))
                                    .collect::<Vec<_>>()
                                    .join(", ")
                            ),
                        )
                        .with_suggestion(&label, labels.by_name.keys().map(String::as_str)),
                    );
                }
                None => self.diagnostics.push(
                    unresolved(arm.label.span, &label, &format!("a target role of {owner}"))
                        .with_suggestion(&label, labels.by_name.keys().map(String::as_str)),
                ),
            }
        }
        for (path, key) in target_paths.iter().zip(targets) {
            if let Some(key) = key
                && !seen.contains_key(key)
            {
                self.diagnostics.push(error(
                    Code::RoleMismatch,
                    path.span,
                    format!("{owner} targets role `{key}` but has no arm for it"),
                ));
            }
        }
        self.arm_roles = Some(scope);
        for arm in arms {
            check_unique(&arm.binders, self.diagnostics);
            let mut locals = outer.clone();
            locals.extend(
                arm.binders
                    .iter()
                    .map(|binder| (binder.text.as_str(), BindingKind::Value)),
            );
            self.expr(&arm.body, &locals, Position::Plain);
            for shift in &arm.shared {
                self.require(&shift.systematic, Reference::BoundedSystematic);
                self.expr(&shift.along, &Locals::new(), Position::Plain);
            }
        }
        self.arm_roles = None;
    }

    fn judges(&mut self, judges: &[Spanned<Judge>], compare: Option<&ResolvedCompare>) {
        let global = Locals::new();
        let statistics = compare.map_or_else(Vec::new, ResolvedCompare::accept_statistic_names);
        let accept_locals = statistics
            .iter()
            .map(|name| (name.as_str(), BindingKind::Value))
            .collect();
        for judge in judges {
            match &judge.node {
                Judge::At(bindings) | Judge::Witness(bindings) => {
                    check_unique(
                        bindings.iter().map(|binding| &binding.name),
                        self.diagnostics,
                    );
                    for expr in bindings.iter().flat_map(|binding| binding.value.exprs()) {
                        self.expr(expr, &global, Position::Plain);
                    }
                }
                Judge::Accept(expr) => self.expr(expr, &accept_locals, Position::Plain),
                Judge::Assuming(paths) => self.require_all(paths, Reference::Assumption),
                Judge::Expect { .. } => {}
            }
        }
    }

    fn prop(&mut self, prop: &Prop, outer: &Locals<'_>) {
        match prop {
            Prop::Forall { var, domain, body } | Prop::Exists { var, domain, body } => {
                match domain {
                    Domain::Interval { lo, hi, .. } => {
                        self.expr(lo, outer, Position::Plain);
                        self.expr(hi, outer, Position::Plain);
                    }
                    Domain::Family(path) => self.require(path, Reference::Table),
                }
                let mut locals = outer.clone();
                locals.insert(
                    &var.text,
                    if matches!(domain, Domain::Interval { .. }) {
                        BindingKind::Coordinate
                    } else {
                        BindingKind::Value
                    },
                );
                self.prop(body, &locals);
            }
            Prop::Limit { var, to, lhs, rhs } => {
                self.expr(to, outer, Position::Plain);
                let mut locals = outer.clone();
                locals.insert(&var.text, BindingKind::Value);
                self.expr(lhs, &locals, Position::Plain);
                self.expr(rhs, &locals, Position::Plain);
            }
            Prop::Invariant {
                target,
                vars,
                images,
            } => {
                self.invariant(target, vars, images, outer);
            }
            Prop::Ode(ode) => {
                let mut seen = BTreeSet::new();
                for eq in &ode.equations {
                    if eq.state.text == ode.var.text || !seen.insert(eq.state.text.as_str()) {
                        self.diagnostics.push(Diagnostic::syntax_error(
                            Code::DuplicateDefinition,
                            eq.state.span,
                            format!("`{}` names more than one `ode` variable", eq.state.text),
                            "give each state and the independent variable distinct names",
                        ));
                    }
                }
                self.ode_pieces(ode);
                ode.exprs(|expr, bound| {
                    let mut locals = outer.clone();
                    for name in bound {
                        locals.insert(name, BindingKind::Coordinate);
                    }
                    self.expr(expr, &locals, Position::Plain);
                });
            }
            Prop::Holds(expr) => self.expr(expr, outer, Position::Plain),
        }
    }

    fn ode_pieces(&mut self, ode: &Ode) {
        let states: BTreeSet<&str> = ode
            .equations
            .iter()
            .map(|eq| eq.state.text.as_str())
            .collect();
        for piece in &ode.pieces {
            let mut seen = BTreeSet::new();
            for surrogate in &piece.surrogates {
                let name = surrogate.state.text.as_str();
                if !states.contains(name) {
                    self.diagnostics.push(Diagnostic::syntax_error(
                        Code::UnresolvedName,
                        surrogate.state.span,
                        format!("`{name}` is not a state of this `ode`"),
                        "give surrogates only for the states declared in `{ y' = F from y0, ... }`",
                    ));
                } else if !seen.insert(name) {
                    self.diagnostics.push(Diagnostic::syntax_error(
                        Code::DuplicateClause,
                        surrogate.state.span,
                        format!("`{name}` has more than one surrogate on this piece"),
                        "give each state one surrogate per piece",
                    ));
                } else if Ode::bounds(piece, surrogate).is_none() {
                    self.diagnostics.push(Diagnostic::syntax_error(
                        Code::MissingClause,
                        surrogate.state.span,
                        format!("the surrogate for `{name}` has no residual and error bounds"),
                        "write `residual <= eps, error <= delta` after the surrogate or after the piece",
                    ));
                }
            }
            let anchor = piece.on.as_ref().map_or(ode.var.span, |on| on.span);
            for eq in &ode.equations {
                if !seen.contains(eq.state.text.as_str()) && states.contains(eq.state.text.as_str())
                {
                    self.diagnostics.push(Diagnostic::syntax_error(
                        Code::MissingClause,
                        anchor,
                        format!("the piece has no surrogate for `{}`", eq.state.text),
                        format!("add `{} approx ...` to the piece", eq.state.text),
                    ));
                }
            }
            if piece.bounds.is_some() && piece.surrogates.iter().all(|s| s.bounds.is_some()) {
                self.diagnostics.push(Diagnostic::syntax_error(
                    Code::DuplicateClause,
                    anchor,
                    "every surrogate of the piece states its own bounds, so the piece's `residual <= ..., error <= ...` applies to none",
                    "remove the piece's bounds or the surrogates' own",
                ));
            }
        }
    }

    fn invariant(&mut self, target: &Path, vars: &[Ident], images: &[Expr], outer: &Locals<'_>) {
        let dotted = target.dotted();
        let program = self.program;
        let mut locals = outer.clone();
        let key = self.resolve_name(&dotted, target.span, &|p, key| {
            p.bridges.contains_key(key) || p.theories.contains_key(key) || p.defs.contains_key(key)
        });
        match key.as_deref() {
            Some(key) => {
                let theory = match program.bridges.get(key) {
                    Some(bridge) => self.bridge_theory(bridge),
                    None => program.theories.get(key),
                };
                if let Some(theory) = theory {
                    for level in self.theory_chain(theory).into_iter().rev() {
                        bind_params(&mut locals, &level.params);
                    }
                } else if let Some(def) = program.defs.get(key) {
                    bind_params(&mut locals, &def.def.params);
                }
            }
            None => {
                self.diagnostics
                    .push(
                        self.ambiguous_import(&dotted, target.span)
                            .unwrap_or_else(|| {
                                unresolved(
                                    target.span,
                                    &dotted,
                                    "a prediction, definition, or theory",
                                )
                            }),
                    )
            }
        }
        for var in vars {
            if !(locals.contains_key(var.text.as_str()) || self.is_value(&var.text)) {
                self.diagnostics
                    .push(unresolved(var.span, &var.text, "a name"));
            }
        }
        for image in images {
            self.expr(image, &locals, Position::Plain);
        }
    }

    fn expr(&mut self, expr: &Expr, locals: &Locals<'_>, position: Position) {
        match &expr.kind {
            ExprKind::Name(path) => {
                self.check_row_value(path, locals);
                if !(self.expr_path(path, locals, false, position)
                    || (matches!(position, Position::MaskCovariate { .. })
                        && path.segments.len() == 1))
                {
                    self.diagnostics
                        .push(self.missing_expression(path, locals, false));
                }
            }
            ExprKind::Unary { operand, .. } => self.expr(operand, locals, position),
            ExprKind::Binary { lhs, rhs, .. } => {
                self.expr(lhs, locals, position);
                self.expr(rhs, locals, position);
            }
            ExprKind::Chain { first, links } => {
                self.expr(first, locals, position);
                for (_, expr) in links {
                    self.expr(expr, locals, position);
                }
            }
            ExprKind::Call { callee, args } => {
                if callee.segments.len() > 1 && self.certified_state(callee) {
                    for arg in args {
                        self.expr(&arg.value, locals, position);
                    }
                    return;
                }
                if callee.segments.len() > 1 {
                    self.check_row_value(callee, locals);
                }
                if !self.expr_path(callee, locals, true, position) {
                    self.diagnostics
                        .push(self.missing_expression(callee, locals, true));
                }
                for arg in args {
                    self.expr(&arg.value, locals, position);
                }
            }
            ExprKind::Deriv { var, body } => {
                if !matches!(
                    locals.get(var.dotted().as_str()),
                    Some(
                        BindingKind::Coordinate
                            | BindingKind::MemberCoordinate
                            | BindingKind::VariantParam
                    )
                ) {
                    self.diagnostics.push(unresolved(
                        var.span,
                        &var.dotted(),
                        "an independent scalar coordinate",
                    ));
                }
                self.expr(body, locals, position);
            }
            ExprKind::If { guard, yes, no } => {
                for e in [guard, yes, no] {
                    self.expr(e, locals, position);
                }
            }
            ExprKind::Let { var, value, body } => {
                self.check_row_shadow(var, locals);
                self.expr(value, locals, position);
                let mut inner = locals.clone();
                inner.insert(&var.text, BindingKind::Alias);
                self.expr(body, &inner, position);
            }
            ExprKind::Fold {
                op,
                var,
                over,
                body,
            } => {
                self.check_row_shadow(var, locals);
                let discrete_range = matches!(op.dotted().as_str(), "sum" | "prod")
                    && matches!(&over.kind, ExprKind::Call { callee, .. } if callee.dotted() == "range");
                let artifact = match &over.kind {
                    ExprKind::Name(path) if matches!(op.dotted().as_str(), "sum" | "prod") => self
                        .denoted(self.module, &path.dotted(), &|p, key| {
                            p.artifacts.contains_key(key)
                        })
                        .map(|key| (path, self.program.artifacts[&key].is_table())),
                    _ => None,
                };
                if let Some((path, is_table)) = artifact {
                    let shadowed = path
                        .segments
                        .first()
                        .is_some_and(|head| locals.contains_key(head.text.as_str()));
                    if shadowed || !is_table {
                        self.diagnostics.push(error(
                            Code::MethodGoalMismatch,
                            over.span,
                            "artifact folds require an unshadowed table artifact".into(),
                        ));
                    }
                }
                if !matches!(op.segments.as_slice(), [name] if FOLD_OPERATORS.contains(&name.text.as_str()))
                {
                    self.diagnostics.push(
                        unresolved(op.span, &op.dotted(), "a fold operator")
                            .with_suggestion(&op.dotted(), FOLD_OPERATORS.iter().copied()),
                    );
                }
                if matches!(op.dotted().as_str(), "sum" | "prod")
                    && let ExprKind::Name(path) = &over.kind
                    && let Some(key) = self.denoted(self.module, &path.dotted(), &|p, key| {
                        p.tables.contains_key(key)
                    })
                {
                    // A named inline fold source denotes the table even under a scalar binder.
                    self.record_reference(&key);
                    if let Some(reads) = &mut self.reads {
                        reads.table(self.item, path.span, &key);
                    }
                    self.rewrite_path(path.span, vec![key], true);
                } else {
                    self.expr(over, locals, position);
                }
                let mut locals = locals.clone();
                locals.insert(
                    &var.text,
                    if matches!(op.dotted().as_str(), "integral" | "certified_root")
                        || discrete_range
                    {
                        BindingKind::Coordinate
                    } else if artifact.is_some() {
                        BindingKind::ArtifactRow
                    } else {
                        BindingKind::InlineRow
                    },
                );
                self.expr(body, &locals, position);
            }
            ExprKind::Array(items) => {
                for item in items {
                    self.expr(item, locals, position);
                }
            }
            ExprKind::Subscript { base, index } => {
                self.expr(base, locals, position);
                self.expr(index, locals, position);
            }
            ExprKind::Lookup {
                var,
                table,
                predicate,
                body,
            } => {
                self.check_row_shadow(var, locals);
                self.expr(table, locals, Position::Plain);
                let mut inner = locals.clone();
                inner.insert(&var.text, BindingKind::ArtifactRow);
                self.expr(predicate, &inner, position);
                self.expr(body, &inner, position);
            }
            ExprKind::RowIndex { table, index } => {
                self.expr(table, locals, Position::Plain);
                self.expr(index, locals, position);
            }
            ExprKind::Index { base, .. } => {
                if let ExprKind::Name(path) = &base.kind
                    && matches!(path.segments.as_slice(), [head] if matches!(locals.get(head.text.as_str()), Some(BindingKind::ArtifactRow | BindingKind::InlineRow)))
                {
                    return;
                }
                if let ExprKind::Name(path) = &base.kind
                    && let Some(key) = self.denoted(self.module, &path.dotted(), &|p, key| {
                        p.artifacts
                            .get(key)
                            .is_some_and(ResolvedArtifact::is_typed_table)
                    })
                {
                    let local = path
                        .segments
                        .first()
                        .is_some_and(|head| locals.contains_key(head.text.as_str()));
                    if local
                        || !matches!(
                            position,
                            Position::VectorValue | Position::MaskCovariate { vector: true }
                        )
                    {
                        self.diagnostics.push(error(
                            Code::MethodGoalMismatch,
                            base.span,
                            format!("typed table `{key}` needs a fold row binder or an unshadowed column in a vector value or covariate mask"),
                        ));
                    }
                }
                if matches!(position, Position::MaskCovariate { .. })
                    && let ExprKind::Name(path) = &base.kind
                {
                    self.require(path, Reference::Indexable);
                } else {
                    let position = match position {
                        Position::MaskCovariate { .. } => Position::Plain,
                        other => other,
                    };
                    self.expr(base, locals, position);
                }
            }
            ExprKind::Number(_)
            | ExprKind::Quantity { .. }
            | ExprKind::Str(_)
            | ExprKind::Hole(_)
            | ExprKind::Error => {}
        }
        if let Some(reads) = &mut self.reads {
            reads.columns(self.item, expr, self.program);
        }
    }

    fn check_row_shadow(&mut self, var: &Ident, locals: &Locals<'_>) {
        if matches!(
            locals.get(var.text.as_str()),
            Some(BindingKind::ArtifactRow)
        ) {
            self.diagnostics.push(error(
                Code::UnexpectedToken,
                var.span,
                format!("table row binder `{}` cannot be shadowed", var.text),
            ));
        }
    }

    fn check_row_value(&mut self, path: &Path, locals: &Locals<'_>) {
        if path.segments.first().is_some_and(|head| {
            matches!(
                locals.get(head.text.as_str()),
                Some(BindingKind::ArtifactRow)
            )
        }) {
            self.diagnostics.push(error(
                Code::UnexpectedToken,
                path.span,
                "table row binders must be indexed by a quoted column name".into(),
            ));
        }
    }

    fn is_value(&self, key: &str) -> bool {
        self.is_callable(key)
            || self.program.artifacts.contains_key(key)
            || self.program.tables.contains_key(key)
            || self.program.nuisances.contains_key(key)
            || self.program.conventions.contains_key(key)
            || self.program.observables.contains_key(key)
    }

    fn is_callable(&self, key: &str) -> bool {
        self.program.defs.contains_key(key)
            || self.program.theories.contains_key(key)
            || self.program.conditions.contains_key(key)
            || self.program.bridges.contains_key(key)
    }

    fn check_mixin_capture(&mut self, name: &str, span: Span, call: bool) {
        let Some((theory, mixin, site)) = self.mixin_context else {
            return;
        };
        let owner = self.member_owner(theory, name);
        let own = |origin: &str| symbol_id(self.program, origin) == symbol_id(self.program, mixin);
        if owner.is_some_and(|level| {
            level
                .member_mixins
                .get(name)
                .is_some_and(|origin| own(&origin.mixin))
                || level
                    .overridden_mixin_members
                    .get(name)
                    .is_some_and(|origin| own(&origin.mixin))
        }) {
            return;
        }
        let builtin = MATH_BUILTINS.contains(&name)
            || PRELUDE_FUNCTIONS.contains(&name)
            || (!call && PRELUDE_CONSTANTS.contains(&name));
        // The mixin's own lexical scope decides which module declarations it reads.
        let global = self.lexical_key(self.module, name).is_some_and(|key| {
            if call {
                self.is_callable(key)
            } else {
                self.is_value(key)
            }
        });
        if builtin || global {
            self.diagnostics.push(composition::mixin_capture(
                self.program,
                theory,
                mixin,
                site,
                name,
                span,
            ));
        }
    }

    /// Whether `path` names something an expression may read or call there, recording the rewrite when
    /// the declaration it denotes is not keyed by the path as written.
    fn expr_path(
        &mut self,
        path: &Path,
        locals: &Locals<'_>,
        call: bool,
        position: Position,
    ) -> bool {
        let segments: Vec<&str> = path.segments.iter().map(|s| s.text.as_str()).collect();
        let Some(first) = segments.first() else {
            return false;
        };
        // In an arm body a binder or theory parameter shadows a role, and a role shadows a theory def.
        let shadowed = segments.len() == 1
            && locals
                .get(first)
                .is_some_and(|kind| !matches!(kind, BindingKind::Member));
        let role = self
            .arm_roles
            .as_ref()
            .filter(|_| !shadowed)
            .and_then(|roles| roles.find(path))
            .map(|hit| hit.map(str::to_string));
        match role {
            Some(Ok(key)) => {
                self.rewrite(path.span, vec![ROLE_REF.to_string(), key]);
                return true;
            }
            Some(Err(())) => {
                self.diagnostics.push(unresolved(
                    path.span,
                    &path.dotted(),
                    "one role in scope (several share this leaf, so write the full role path)",
                ));
                return true;
            }
            None => {}
        }
        if !call && segments.len() > 1 && locals.contains_key(path.dotted().as_str()) {
            if let Some(obs) = path.dotted().strip_suffix(".chi2")
                && let Some(key) = self.denoted_observable(self.module, obs)
                && key != obs
            {
                self.rewrite(path.span, vec![key, "chi2".into()]);
            }
            return true;
        }
        if let Some(kind) = locals.get(first)
            && (segments.len() == 1 || self.qualified(self.module, &path.dotted()).is_none())
        {
            if segments.len() == 1
                && matches!(
                    kind,
                    BindingKind::Member
                        | BindingKind::MemberValue
                        | BindingKind::MemberCoordinate
                        | BindingKind::MemberTheory
                        | BindingKind::MemberFunction
                        | BindingKind::VariantParam
                )
            {
                if let Some(reads) = &mut self.reads {
                    reads.member(self.item, path.span, None, first);
                }
                self.check_mixin_capture(first, path.span, call);
            }
            return match segments.len() {
                1 => !call || kind.is_callable(),
                2 => matches!(kind, BindingKind::Theory | BindingKind::MemberTheory),
                _ => false,
            };
        }
        let dotted = path.dotted();
        let declaration = |this: &Self, key: &str| {
            key != dotted
                || this.module_of(key) != this.module
                || this.program.theories.contains_key(this.item)
                || this.program.bridges.contains_key(this.item)
        };
        if !call
            && let Some(key) = self.denoted_observable(self.module, &dotted)
            && let Some((fit, _, _)) = self.program.fit_target(&key)
        {
            self.record_reference(fit);
            self.record_reference(&key);
            if let Some(reads) = &mut self.reads {
                reads.operand(self.item, path.span);
            }
            let declaration = declaration(self, &key);
            self.rewrite_path(path.span, vec![key], declaration);
            return true;
        }
        let admits = |this: &Self, key: &str| {
            if call {
                this.is_callable(key)
            } else {
                this.is_value(key)
                    || (position == Position::Noise && this.program.bounded.contains_key(key))
            }
        };
        if let Some((key, member)) = self.direct_binding(self.module, &dotted) {
            self.record_reference(key);
            return match member {
                None if admits(self, key) => {
                    if let Some(reads) = &mut self.reads {
                        if self.program.defs.contains_key(key) {
                            reads.global(self.item, path.span, key);
                        } else if self.program.observables.contains_key(key) {
                            reads.operand(self.item, path.span);
                        } else if self.program.artifacts.contains_key(key)
                            || self.program.tables.contains_key(key)
                        {
                            reads.table(self.item, path.span, key);
                        }
                    }
                    let declaration = declaration(self, key);
                    self.rewrite_path(path.span, vec![key.to_string()], declaration);
                    true
                }
                Some(member) if self.is_member(key, member) => {
                    self.rewrite_member(path, key, member);
                    true
                }
                // A module-qualified theory may expose a prediction group from its mixins.
                Some(_) if !call => match self.prediction_key(self.module, &dotted) {
                    Some(group) => {
                        self.record_reference(group);
                        self.rewrite_path(path.span, vec![group.to_owned()], true);
                        true
                    }
                    None => false,
                },
                _ => false,
            };
        }
        if let Some(diagnostic) = self.ambiguous_import(&dotted, path.span) {
            self.diagnostics.push(diagnostic);
            return true;
        }
        if let Some((key, member)) = self.lexical_member(self.module, &dotted) {
            self.record_reference(key);
            if self.is_member(key, member) {
                self.rewrite_member(path, key, member);
                return true;
            }
        }
        if !call && let Some(key) = self.prediction_key(self.module, &dotted) {
            self.record_reference(key);
            self.rewrite_path(path.span, vec![key.to_owned()], key != dotted);
            return true;
        }
        if segments.len() == 1
            && (MATH_BUILTINS.contains(first)
                || PRELUDE_FUNCTIONS.contains(first)
                || (!call && PRELUDE_CONSTANTS.contains(first)))
        {
            if call
                && matches!(*first, "len" | "interp_linear" | "interp_monotone")
                && let Some(reads) = &mut self.reads
            {
                reads.builtin(self.item, path.span);
            }
            self.rewrite(path.span, vec![format!("{BUILTIN_PREFIX}{first}")]);
            return true;
        }
        false
    }

    fn rewrite_member(&mut self, path: &Path, key: &str, member: &str) {
        if let Some(reads) = &mut self.reads {
            if self.program.theories.contains_key(key) {
                reads.member(self.item, path.span, Some(key), member);
            } else if self.program.tables.contains_key(key) {
                reads.table(self.item, path.span, key);
            }
        }
        self.rewrite_path(path.span, vec![key.to_owned(), member.to_owned()], true);
    }

    fn member_owner(&self, theory: &'a ResolvedTheory, name: &str) -> Option<&'a ResolvedTheory> {
        self.theory_chain(theory).into_iter().find(|level| {
            level.defs.contains_key(name) || level.params.iter().any(|p| p.name.text == name)
        })
    }

    fn is_member(&self, owner: &str, member: &str) -> bool {
        self.program
            .theories
            .get(owner)
            .and_then(|theory| self.member_owner(theory, member))
            .is_some()
            || self
                .program
                .bridges
                .get(owner)
                .is_some_and(|bridge| bridge.arms.iter().any(|arm| arm.leaf() == member))
            || self
                .program
                .tables
                .get(owner)
                .is_some_and(|table| table.rows.iter().any(|row| row.label.text == member))
    }
}

/// Visits every path of a resolved item that may name a declaration; binders are not paths.
#[doc(hidden)]
#[doc(hidden)]
pub trait Visit {
    fn path(&mut self, key: &str, path: &mut Path);

    /// Takes over a root expression, given the `Function` formals in scope; `false` walks its paths.
    fn root(&mut self, _expr: &mut Expr, _formals: &[String]) -> bool {
        false
    }
}

impl<F: FnMut(&str, &mut Path)> Visit for F {
    fn path(&mut self, key: &str, path: &mut Path) {
        self(key, path);
    }
}

pub struct Paths<'f> {
    pub key: &'f str,
    pub f: &'f mut dyn Visit,
}

impl Paths<'_> {
    fn path(&mut self, path: &mut Path) {
        self.f.path(self.key, path);
    }

    fn paths(&mut self, paths: &mut [Path]) {
        for path in paths {
            self.path(path);
        }
    }

    fn name(&mut self, name: &mut String, span: Span) {
        let mut path = Path {
            declaration: false,
            segments: name
                .split('.')
                .map(|text| Ident {
                    text: text.to_string(),
                    span,
                })
                .collect(),
            span,
        };
        self.path(&mut path);
        *name = path.dotted();
    }

    fn ty(&mut self, ty: &mut Type) {
        if let Type::Named { args, .. } = ty {
            for arg in args {
                if let TypeArg::Name(path) = arg {
                    self.path(path);
                }
            }
        }
    }

    fn def(&mut self, def: &mut Def) {
        if let Some(fixed) = &mut def.fixed {
            self.path(&mut fixed.source);
            self.path(&mut fixed.premise);
        }
        self.params(&mut def.params);
        if let Some(ty) = &mut def.ty {
            self.ty(ty);
        }
        let formals: Vec<String> = def
            .params
            .iter()
            .filter(|param| param.ty.is_function())
            .map(|param| param.name.text.clone())
            .collect();
        for expr in def.guard.iter_mut().chain([&mut def.body]) {
            if !self.f.root(expr, &formals) {
                self.walk(expr);
            }
        }
    }

    fn params(&mut self, params: &mut [Param]) {
        for param in params {
            self.ty(&mut param.ty);
            if let Some((lo, hi)) = &mut param.bounds {
                self.expr(lo);
                self.expr(hi);
            }
        }
    }

    fn arms(&mut self, arms: &mut [Arm]) {
        for arm in arms {
            self.path(&mut arm.label);
            self.expr(&mut arm.body);
            for shift in &mut arm.shared {
                self.path(&mut shift.systematic);
                self.expr(&mut shift.along);
            }
        }
    }

    #[doc(hidden)]
    pub fn expr(&mut self, expr: &mut Expr) {
        if !self.f.root(expr, &[]) {
            self.walk(expr);
        }
    }

    fn walk(&mut self, expr: &mut Expr) {
        match &mut expr.kind {
            ExprKind::Name(path) => self.path(path),
            ExprKind::Unary { operand, .. } => self.walk(operand),
            ExprKind::Binary { lhs, rhs, .. } => {
                self.walk(lhs);
                self.walk(rhs);
            }
            ExprKind::Chain { first, links } => {
                self.walk(first);
                for (_, expr) in links {
                    self.walk(expr);
                }
            }
            ExprKind::Call { callee, args } => {
                self.path(callee);
                for arg in args {
                    self.walk(&mut arg.value);
                }
            }
            ExprKind::Deriv { body, .. } => self.walk(body),
            ExprKind::If { guard, yes, no } => {
                for e in [guard, yes, no] {
                    self.walk(e);
                }
            }
            ExprKind::Let {
                value: over, body, ..
            }
            | ExprKind::Fold { over, body, .. } => {
                self.walk(over);
                self.walk(body);
            }
            ExprKind::Array(items) => {
                for item in items {
                    self.walk(item);
                }
            }
            ExprKind::Subscript { base, index } => {
                self.walk(base);
                self.walk(index);
            }
            ExprKind::Lookup {
                table,
                predicate,
                body,
                ..
            } => {
                self.walk(table);
                self.walk(predicate);
                self.walk(body);
            }
            ExprKind::RowIndex { table, index } => {
                self.walk(table);
                self.walk(index);
            }
            ExprKind::Index { base, .. } => self.walk(base),
            ExprKind::Number(_)
            | ExprKind::Quantity { .. }
            | ExprKind::Str(_)
            | ExprKind::Hole(_)
            | ExprKind::Error => {}
        }
    }

    pub(crate) fn prop(&mut self, prop: &mut Prop) {
        match prop {
            Prop::Forall { domain, body, .. } | Prop::Exists { domain, body, .. } => {
                match domain {
                    Domain::Interval { lo, hi, .. } => {
                        self.expr(lo);
                        self.expr(hi);
                    }
                    Domain::Family(path) => self.path(path),
                }
                self.prop(body);
            }
            Prop::Limit { to, lhs, rhs, .. } => {
                self.expr(to);
                self.expr(lhs);
                self.expr(rhs);
            }
            Prop::Invariant { target, images, .. } => {
                self.path(target);
                for image in images {
                    self.expr(image);
                }
            }
            Prop::Ode(ode) => {
                ode.exprs_mut(|expr| self.expr(expr));
            }
            Prop::Holds(expr) => self.expr(expr),
        }
    }

    fn stages(&mut self, stages: &mut [Spanned<Stage>]) {
        for stage in stages {
            match &mut stage.node {
                Stage::Value(expr)
                | Stage::Transform { body: expr, .. }
                | Stage::Select {
                    predicate: expr, ..
                } => self.expr(expr),
                Stage::Shared { nuisance, along } => {
                    self.path(nuisance);
                    self.expr(along);
                }
                Stage::Bounded { bound, along, .. } => {
                    self.expr(bound);
                    self.expr(along);
                }
                Stage::Noise { model, assuming } => {
                    self.expr(model);
                    self.paths(assuming);
                }
                Stage::Conditioned {
                    requires,
                    valid_when,
                    ..
                } => {
                    self.paths(requires);
                    if let Some(predicate) = valid_when {
                        self.expr(predicate);
                    }
                }
                Stage::DerivedFrom(paths) | Stage::Assuming(paths) | Stage::NoNoise(paths) => {
                    self.paths(paths)
                }
                Stage::Supersedes { target, unless } => {
                    self.path(target);
                    self.paths(unless);
                }
            }
        }
    }

    fn judges(&mut self, judges: &mut [Spanned<Judge>]) {
        for judge in judges {
            match &mut judge.node {
                Judge::At(bindings) | Judge::Witness(bindings) => {
                    for binding in bindings {
                        match &mut binding.value {
                            BindingValue::Exact(expr) => self.expr(expr),
                            BindingValue::Interval { lo, hi } => {
                                self.expr(lo);
                                self.expr(hi);
                            }
                        }
                    }
                }
                Judge::Accept(expr) => self.expr(expr),
                Judge::Assuming(paths) => self.paths(paths),
                Judge::Expect { .. } => {}
            }
        }
    }
}

/// Calls `f` with each item's key and every path in the item that may name a declaration.
#[doc(hidden)]
pub fn for_each_path(program: &mut ResolvedProgram, mut f: &mut dyn FnMut(&str, &mut Path)) {
    visit_program(program, &mut f);
}

/// Visits every path, and offers every root expression, in each item of the program.
pub(crate) fn visit_program(program: &mut ResolvedProgram, f: &mut dyn Visit) {
    for (key, paths) in &mut program.assumption_bundles {
        Paths { key, f: &mut *f }.paths(paths);
    }
    for (key, item) in &mut program.mixins {
        let ItemKind::Mixin {
            members,
            predictions,
            ..
        } = &mut item.kind
        else {
            unreachable!();
        };
        let mut visit = Paths { key, f: &mut *f };
        for member in members {
            match &mut member.node {
                Member::Param(param) => visit.params(std::slice::from_mut(param)),
                Member::Assume(paths) | Member::Relax(paths) => visit.paths(paths),
                Member::Include(path) => visit.path(path),
                Member::Where(expr) => visit.expr(expr),
                Member::Def(def) => visit.def(def),
            }
        }
        for prediction in predictions {
            if let ItemKind::Predict {
                targets,
                grants,
                arms,
                ..
            } = &mut prediction.kind
            {
                visit.paths(targets);
                if let Some(grants) = grants {
                    visit.paths(&mut grants.node);
                }
                visit.arms(arms);
            }
        }
    }
    for (key, a) in &mut program.assumptions {
        if let Some(d) = &mut a.discharge {
            let mut visit = Paths { key, f: &mut *f };
            visit.prop(&mut d.states);
            if let Some(claim) = &mut d.claim {
                visit.path(claim);
            }
        }
    }
    for (key, fit) in &mut program.fits {
        let fit = &mut fit.decl;
        let mut v = Paths { key, f: &mut *f };
        v.paths(&mut fit.observed);
        v.path(&mut fit.model);
        if let Some(e) = &mut fit.offset {
            v.expr(e);
        }
        for c in &mut fit.clauses {
            match &mut c.node {
                FitClause::Pin(_, p) => v.path(p),
                FitClause::Projected {
                    basis, rounding, ..
                } => {
                    v.path(basis);
                    if let Some(bound) = rounding {
                        v.expr(bound);
                    }
                }
                FitClause::Free(_, Some((a, b))) | FitClause::Valid(_, (a, b)) => {
                    v.expr(a);
                    v.expr(b);
                }
                FitClause::Defect(bound) => v.expr(bound),
                FitClause::Emit(items) => {
                    for e in items {
                        v.path(&mut e.role);
                        v.expr(&mut e.expr);
                    }
                }
                _ => {}
            }
        }
        v.judges(&mut fit.judges);
    }
    for (key, c) in &mut program.correlations {
        let mut visit = Paths { key, f: &mut *f };
        visit.paths(&mut c.pair);
        visit.expr(&mut c.cov);
        visit.paths(&mut c.assuming);
    }
    for (key, r) in &mut program.releases {
        let mut visit = Paths { key, f: &mut *f };
        for path in r.objects.iter_mut().chain(&mut r.covariance) {
            visit.path(path);
        }
    }
    for (key, role) in &mut program.roles {
        let mut visit = Paths { key, f: &mut *f };
        for coordinate in &mut role.coordinates {
            visit.path(&mut coordinate.role);
        }
    }
    for (key, artifact) in &mut program.artifacts {
        let mut visit = Paths { key, f: &mut *f };
        visit.ty(&mut artifact.ty);
        if let Some(r) = &mut artifact.release {
            visit.path(r);
        }
        for axes in &mut artifact.axes {
            visit.path(axes);
        }
        visit.paths(&mut artifact.includes);
        for pin in &mut artifact.pins {
            match &mut pin.node {
                Pin::Release(path) => visit.path(path),
                Pin::Axes(paths) => visit.paths(paths),
                Pin::Coordinates(coordinates) => {
                    for coordinate in coordinates {
                        visit.path(&mut coordinate.role);
                    }
                }
                Pin::Includes(paths) => visit.paths(paths),
                Pin::Producer(_)
                | Pin::Input(_)
                | Pin::Delimiter(_)
                | Pin::Layout(_)
                | Pin::Labels(_)
                | Pin::Objects(_)
                | Pin::Hdu(_)
                | Pin::From(_)
                | Pin::Rows(_) => {}
            }
        }
    }
    for (key, table) in &mut program.tables {
        let mut visit = Paths { key, f: &mut *f };
        for cell in table.rows.iter_mut().flat_map(|row| &mut row.cells) {
            visit.expr(cell);
        }
    }
    for (key, nuisance) in &mut program.nuisances {
        let mut visit = Paths { key, f: &mut *f };
        visit.ty(&mut nuisance.ty);
        visit.expr(&mut nuisance.prior);
        visit.paths(&mut nuisance.assuming);
    }
    for (key, convention) in &mut program.conventions {
        let mut visit = Paths { key, f: &mut *f };
        visit.ty(&mut convention.ty);
        visit.expr(&mut convention.value);
    }
    for (key, bounded) in &mut program.bounded {
        let mut visit = Paths { key, f: &mut *f };
        visit.expr(&mut bounded.bound);
        visit.paths(&mut bounded.assuming);
    }
    for (key, observable) in &mut program.observables {
        let mut visit = Paths { key, f: &mut *f };
        visit.ty(&mut observable.ty);
        visit.stages(&mut observable.stages);
    }
    for (key, theory) in &mut program.theories {
        let mut visit = Paths { key, f: &mut *f };
        if let Some((parent, span)) = &mut theory.extends {
            visit.name(parent, *span);
        }
        visit.paths(&mut theory.grants);
        visit.paths(&mut theory.relaxations);
        visit.paths(&mut theory.includes);
        visit.paths(&mut theory.without);
        for param in theory
            .overridden_mixin_members
            .values_mut()
            .filter_map(|member| member.parameter.as_mut())
        {
            Paths {
                key: &param.key,
                f: &mut *visit.f,
            }
            .params(std::slice::from_mut(&mut param.param));
        }
        visit.params(&mut theory.params);
        for constraint in &mut theory.constraints {
            visit.expr(&mut constraint.predicate);
        }
        for def in theory.defs.values_mut() {
            visit.def(def);
        }
    }
    for (key, def) in &mut program.defs {
        Paths { key, f: &mut *f }.def(&mut def.def);
    }
    for (key, bridge) in &mut program.bridges {
        let mut visit = Paths { key, f: &mut *f };
        if bridge.mixin.is_none() {
            visit.name(&mut bridge.theory, bridge.theory_span);
        }
        visit.paths(&mut bridge.targets);
        visit.paths(&mut bridge.grants);
        visit.arms(&mut bridge.arms);
    }
    for (key, reduction) in &mut program.reductions {
        let mut visit = Paths { key, f: &mut *f };
        visit.paths(&mut reduction.inputs);
        visit.paths(&mut reduction.targets);
        visit.paths(&mut reduction.requires);
        visit.paths(&mut reduction.grants);
        for predicate in &mut reduction.valid_when {
            visit.expr(predicate);
        }
        visit.arms(&mut reduction.arms);
    }
    for (key, condition) in &mut program.conditions {
        let mut visit = Paths { key, f: &mut *f };
        visit.params(&mut condition.params);
        visit.prop(&mut condition.body);
    }
    for (key, claim) in &mut program.claims {
        let mut visit = Paths { key, f: &mut *f };
        match &mut claim.goal {
            Goal::Relation {
                subject, condition, ..
            } => {
                visit.expr(subject);
                visit.expr(condition);
            }
            Goal::Prop(prop) => visit.prop(prop),
        }
        visit.paths(&mut claim.discharges);
        visit.judges(&mut claim.judges);
    }
    for (key, compare) in &mut program.compares {
        let mut visit = Paths { key, f: &mut *f };
        visit.paths(&mut compare.observed);
        visit.expr(&mut compare.model);
        visit.judges(&mut compare.judges);
    }
    for (key, scope) in &mut program.scopes {
        let mut visit = Paths { key, f: &mut *f };
        for entry in &mut scope.entries {
            match &mut entry.node {
                ScopeEntry::Obligation { target, after } => {
                    visit.path(target);
                    visit.paths(after);
                }
                ScopeEntry::AuditBlock {
                    observed,
                    accept,
                    replacements,
                    after,
                    ..
                } => {
                    visit.paths(observed);
                    for budget in replacements {
                        visit.paths(&mut budget.observed);
                    }
                    for expr in accept.iter_mut().filter(|e| !is_alpha_cut(e)) {
                        visit.expr(expr);
                    }
                    visit.paths(after);
                }
                ScopeEntry::Policy(ScopePolicy::Baseline(p)) => visit.path(p),
                ScopeEntry::Policy(
                    ScopePolicy::Allow(paths) | ScopePolicy::ShareWitness(paths),
                ) => visit.paths(paths),
                ScopeEntry::Policy(_) | ScopeEntry::Open { .. } | ScopeEntry::Note { .. } => {}
            }
        }
    }
}

/// Rewrites every recorded reference to the key it denotes, so later stages read one flat namespace. A
/// reference that could not be rewritten would silently read another declaration, so it is an error.
fn apply_rewrites(
    rewrites: &Rewrites,
    diagnostics: &mut Vec<Diagnostic>,
    walk: impl FnOnce(&mut dyn FnMut(&str, &mut Path)),
) {
    if rewrites.is_empty() {
        return;
    }
    let mut applied: BTreeSet<(String, Span)> = BTreeSet::new();
    let mut apply = |key: &str, path: &mut Path| {
        if let Some(rewrite) = rewrites.get(key).and_then(|spans| spans.get(&path.span)) {
            let span = path.span;
            path.declaration = rewrite.declaration;
            path.segments = rewrite
                .segments
                .iter()
                .map(|text| Ident {
                    text: text.clone(),
                    span,
                })
                .collect();
            applied.insert((key.to_string(), span));
        }
    };
    walk(&mut apply);
    for (key, spans) in rewrites {
        for (span, rewrite) in spans {
            if !applied.contains(&(key.clone(), *span)) {
                diagnostics.push(unresolved(
                    *span,
                    &rewrite.segments.join("."),
                    "a name in scope",
                ));
            }
        }
    }
}

/// Why a claim cannot discharge a premise outside its trust domain.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DischargeBarrier {
    /// Only the standard library discharges a standard-library premise.
    StdPremise,
    /// Under an audit a candidate discharges only its own premises.
    RefereePremise,
}

fn in_std(program: &ResolvedProgram, key: &str) -> bool {
    program
        .symbol_origins
        .get(key)
        .is_some_and(|(module, _)| match module.as_str() {
            ENTRY => program.entry_is_std,
            module => plumb_stdlib::is_std_module(module),
        })
}

/// The barrier that keeps a claim, standard-library or audit candidate as flagged, from
/// discharging `premise`.
pub fn discharge_barrier(
    program: &ResolvedProgram,
    premise: &ResolvedAssumption,
    claim_in_std: bool,
    claim_is_candidate: bool,
) -> Option<DischargeBarrier> {
    if in_std(program, &premise.name) && !claim_in_std {
        Some(DischargeBarrier::StdPremise)
    } else if claim_is_candidate && !program.candidate_files.contains(&premise.span.file) {
        Some(DischargeBarrier::RefereePremise)
    } else {
        None
    }
}

/// Whether a claim written in the entry module could discharge `premise`: a declared premise of a
/// dischargeable kind inside the entry's trust domain.
pub fn entry_can_discharge(program: &ResolvedProgram, premise: &str) -> bool {
    program.assumptions.get(premise).is_some_and(|premise| {
        premise.kind.dischargeable()
            && discharge_barrier(
                program,
                premise,
                program.entry_is_std,
                !program.candidate_files.is_empty(),
            )
            .is_none()
    })
}

/// What to do instead of discharging a premise of `kind`.
pub(crate) fn undischargeable_help(kind: AssumptionKind) -> &'static str {
    match kind {
        AssumptionKind::RegimeApproximation => {
            "restate the approximation as a `MathematicalPremise` or `NumericalApproximation` that states its bound, or derive it directly"
        }
        AssumptionKind::PhysicalOntology
        | AssumptionKind::CalibrationAndInstrument
        | AssumptionKind::StatisticalModel
        | AssumptionKind::ParameterDomain => {
            "test this premise against data instead of discharging it with a claim"
        }
        AssumptionKind::MathematicalPremise | AssumptionKind::NumericalApproximation => {
            "state the proposition the claim proves with `states <proposition>`"
        }
    }
}

/// Records each claim's `discharges` on the premise it names, so a downstream module can prove a
/// premise stated upstream. A premise outside the claim's trust domain stays undischarged. A
/// restating claim takes its premise's resolved proposition, or is dropped when it cannot.
fn attach_claim_discharges(
    program: &mut ResolvedProgram,
    restating: &BTreeSet<String>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let mut attached = Vec::new();
    let mut restated = BTreeMap::new();
    for claim in program.claims.values() {
        for target in &claim.discharges {
            let name = target.dotted();
            let Some(premise) = program.assumptions.get(&name) else {
                if program.assumption_bundles.contains_key(&name) {
                    diagnostics.push(error(
                        Code::MethodGoalMismatch,
                        target.span,
                        format!(
                            "`{name}` is an assumption bundle; discharge its premises one by one"
                        ),
                    ));
                }
                continue;
            };
            let barrier = discharge_barrier(
                program,
                premise,
                in_std(program, &claim.name),
                program.candidate_files.contains(&claim.span.file),
            );
            if barrier == Some(DischargeBarrier::StdPremise) {
                diagnostics.push(error(
                    Code::MethodGoalMismatch,
                    target.span,
                    format!("`{name}` is a standard library premise; only the standard library can discharge it"),
                ));
            } else if barrier == Some(DischargeBarrier::RefereePremise) {
                diagnostics.push(error(
                    Code::CandidateForbiddenItem,
                    target.span,
                    format!(
                        "candidate claim `{}` cannot discharge referee premise `{name}`",
                        claim.name
                    ),
                ));
            } else if !premise.kind.dischargeable() {
                diagnostics.push(Diagnostic::syntax_error(
                    Code::MethodGoalMismatch,
                    target.span,
                    format!(
                        "`{name}` has kind `{:?}`; only `MathematicalPremise` and `NumericalApproximation` premises can be discharged",
                        premise.kind
                    ),
                    undischargeable_help(premise.kind),
                ));
            } else if premise.discharge.is_none() {
                diagnostics.push(error(
                    Code::MethodGoalMismatch,
                    target.span,
                    format!("premise `{name}` states no proposition; declare it with `states <proposition>`"),
                ));
            } else {
                if restating.contains(&claim.name)
                    && let Some(d) = &premise.discharge
                {
                    restated.insert(claim.name.clone(), d.states.clone());
                }
                attached.push((name, Path::named(&claim.name, target.span)));
            }
        }
    }
    for name in restating {
        match restated.remove(name) {
            Some(states) => {
                if let Some(claim) = program.claims.get_mut(name) {
                    claim.goal = Goal::Prop(states);
                }
            }
            None => {
                program.claims.remove(name);
            }
        }
    }
    for (name, claim) in attached {
        if let Some(d) = program
            .assumptions
            .get_mut(&name)
            .and_then(|a| a.discharge.as_mut())
        {
            if let Some(other) = &d.claim {
                diagnostics.push(error(
                    Code::DuplicateDefinition,
                    claim.span,
                    format!(
                        "premise `{name}` is already discharged by `{}`",
                        other.dotted()
                    ),
                ));
            } else {
                d.claim = Some(claim);
            }
        }
    }
}

fn witness_paths(witness: &mut BTreeMap<String, Expr>, mut apply: &mut dyn FnMut(&str, &mut Path)) {
    let mut visit = Paths {
        key: "<witness>",
        f: &mut apply,
    };
    for expr in witness.values_mut() {
        visit.expr(expr);
    }
}

/// Gives every theory its effective members: its parent's, then its own, which replace a parent member
/// of the same name. Parents are finished first; a theory on an `extends` cycle keeps its own members.
fn inherit_theory_members(program: &mut ResolvedProgram, diagnostics: &mut Vec<Diagnostic>) {
    let keys: Vec<String> = program.theories.keys().cloned().collect();
    let mut done: BTreeSet<String> = BTreeSet::new();
    for key in keys {
        let mut chain = vec![key];
        let mut cyclic = false;
        while !done.contains(&chain[chain.len() - 1]) {
            let parent = program.theories[&chain[chain.len() - 1]]
                .extends
                .as_ref()
                .map(|(parent, _)| parent.clone())
                .filter(|parent| program.theories.contains_key(parent));
            match parent {
                Some(parent) if chain.contains(&parent) => {
                    cyclic = true;
                    break;
                }
                Some(parent) => chain.push(parent),
                None => break,
            }
        }
        if cyclic {
            continue;
        }
        for name in chain.into_iter().rev() {
            if !done.insert(name.clone()) {
                continue;
            }
            let parent = program.theories[&name]
                .extends
                .as_ref()
                .and_then(|(parent, _)| program.theories.get(parent))
                .cloned();
            let ids = &program.symbol_origins;
            let canonical = |path: &Path| {
                let key = path.dotted();
                ids.get(&key)
                    .cloned()
                    .unwrap_or_else(|| (ENTRY.to_owned(), key))
            };
            let theory = &program.theories[&name];
            if theory.variant
                && let Some(parent) = &parent
            {
                check_variant_swaps(program, theory, parent, diagnostics);
            }
            let theory = program.theories.get_mut(&name).unwrap();
            let own_params = std::mem::take(&mut theory.params);
            let own_defs = std::mem::take(&mut theory.defs);
            let own_grants = std::mem::take(&mut theory.grants);
            let own_mixins = std::mem::take(&mut theory.member_mixins);
            let own_constraints = std::mem::take(&mut theory.constraints);
            if let Some(parent) = parent {
                theory.params = parent.params;
                theory.defs = parent.defs;
                let withheld: BTreeSet<_> = theory.without.iter().map(canonical).collect();
                theory.grants = parent
                    .grants
                    .into_iter()
                    .filter(|g| !withheld.contains(&canonical(g)))
                    .collect();
                theory.origins = parent.origins;
                theory.relaxed = parent.relaxed;
                theory.member_mixins = parent.member_mixins;
                theory.constraints = parent.constraints;
            }
            theory.constraints.extend(own_constraints);
            for param in own_params {
                theory.defs.remove(&param.name.text);
                theory.member_mixins.remove(&param.name.text);
                theory.origins.insert(param.name.text.clone(), name.clone());
                match theory
                    .params
                    .iter_mut()
                    .find(|p| p.name.text == param.name.text)
                {
                    Some(slot) => *slot = param,
                    None => theory.params.push(param),
                }
            }
            for (def_name, def) in own_defs {
                theory.params.retain(|p| p.name.text != def_name);
                theory.member_mixins.remove(&def_name);
                theory.origins.insert(def_name.clone(), name.clone());
                theory.defs.insert(def_name, def);
            }
            theory.member_mixins.extend(own_mixins);
            let relaxations: BTreeSet<_> = theory.relaxations.iter().map(Path::dotted).collect();
            theory
                .grants
                .retain(|grant| !relaxations.contains(&grant.dotted()));
            theory.relaxed.extend(relaxations);
            let is_candidate = |g: &Path| program.candidate_files.contains(&g.span.file);
            for grant in own_grants {
                if !theory.grants.iter().any(|g| {
                    canonical(g) == canonical(&grant) && is_candidate(g) == is_candidate(&grant)
                }) {
                    theory.grants.push(grant);
                }
            }
        }
    }
}

fn check_variant_swaps(
    program: &ResolvedProgram,
    theory: &ResolvedTheory,
    parent: &ResolvedTheory,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let missing = |span, target: &str, kind: &str, help: &str| {
        Diagnostic::syntax_error(
            Code::InvalidVariant,
            span,
            format!(
                "cannot swap {kind} `{target}` because base theory `{}` does not declare it",
                parent.name
            ),
            help,
        )
    };
    for (name, def) in &theory.defs {
        if !parent.defs.contains_key(name) {
            let help = if parent.params.iter().any(|param| param.name.text == *name) {
                format!("write `free {name} in [lo, hi]` to set this parameter's box")
            } else {
                "name a definition of the base theory".into()
            };
            diagnostics.push(missing(def.name.span, name, "definition", &help));
        }
    }

    let id = |name| crate::ir::symbol_id(program, name);
    let owner = id(&theory.name);
    let ancestors: BTreeSet<_> = program
        .theory_chain(parent)
        .iter()
        .map(|level| id(&level.name))
        .collect();
    let mut seen = BTreeMap::new();
    let mut bridges = BTreeSet::new();
    for bridge in program
        .bridges
        .values()
        .filter(|bridge| id(&bridge.theory) == owner && bridges.insert(id(&bridge.name)))
    {
        for grant in &bridge.grants {
            let name = grant.dotted();
            if theory.relaxations.iter().any(|path| path.dotted() == name) {
                diagnostics.push(Diagnostic::syntax_error(
                    Code::InvalidVariant,
                    grant.span,
                    format!("this variant both relaxes `{name}` and assumes it in a replacement prediction"),
                    format!("remove `relax {name}` or remove `{name}` from the prediction's `assuming` clause"),
                ));
            }
        }
        for target in &bridge.targets {
            let role = target.dotted();
            declare(&mut seen, role.clone(), target.span, diagnostics);
            if !program
                .bridges
                .values()
                .any(|base| ancestors.contains(&id(&base.theory)) && base.arm(&role).is_some())
            {
                diagnostics.push(missing(
                    target.span,
                    &role,
                    "prediction for role",
                    "name a role predicted by the base theory",
                ));
            }
        }
    }
}

/// `Scalar[role]` takes its unit from the declared role.
fn infer_scalar_units(program: &mut ResolvedProgram) {
    let roles = &program.roles;
    for observable in program.observables.values_mut() {
        let Type::Named { name, args, .. } = &mut observable.ty else {
            continue;
        };
        if name.text != "Scalar" {
            continue;
        }
        let [TypeArg::Name(role)] = args.as_slice() else {
            continue;
        };
        let Some(declared) = roles.get(&role.dotted()) else {
            continue;
        };
        let unit = match &declared.ty {
            Type::Unit(unit) => TypeArg::Unit(unit.clone()),
            Type::Named { name, .. } => TypeArg::Name(Path {
                declaration: false,
                segments: vec![name.clone()],
                span: name.span,
            }),
        };
        args.push(unit);
    }
}
