use crate::domain::AssumptionKind;
use crate::stdlib::std_modules;
use crate::syntax::ast::{
    Def, Domain, Expr, ExprKind, Goal, Ident, Item, ItemKind, Judge, Member, Method, MethodArg,
    Module, Param, Path, Pin, Prop, ScopeEntry, SelectMode, Stage, Type, TypeArg,
};
use crate::syntax::diag::{Code, Diagnostic, Label};
use crate::syntax::ir::{
    ArtifactKind, ResolvedArtifact, ResolvedAssumption, ResolvedBounded, ResolvedBridge,
    ResolvedClaim, ResolvedCompare, ResolvedCondition, ResolvedConvention, ResolvedDef,
    ResolvedNuisance, ResolvedObservable, ResolvedOpen, ResolvedProgram, ResolvedScope,
    ResolvedTable, ResolvedTheory,
};
use crate::syntax::parser::parse;
use crate::syntax::span::{Span, Spanned};
use std::collections::{BTreeMap, BTreeSet, btree_map::Entry};

const PRELUDE_FUNCTIONS: &[&str] = &[
    "abs",
    "sqrt",
    "exp",
    "ln",
    "log10",
    "min",
    "max",
    "mod",
    "sum",
    "prod",
    "integral",
    "range",
    "gaussian",
    "published_null",
    "published_limit",
    "joint",
    "coincidence",
];

const PRELUDE_CONSTANTS: &[&str] = &["inf", "ones", "pi"];
const FOLD_OPERATORS: &[&str] = &["sum", "prod", "integral", "min", "max"];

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
    let mut declarations = Declarations::default();
    let mut imported_locals = BTreeMap::new();
    let mut wildcard_queue: Vec<String> = Vec::new();
    let mut wildcard_loaded: BTreeSet<String> = BTreeSet::new();

    // Collect entry module items first so entry declarations and obligations are authoritative.
    for module in entry_modules {
        for item in &module.items {
            declarations.collect(item, "<entry>", None, true);
        }
    }

    // Always pull `std.core` as implicit prelude unless checking `std.core` itself.
    if !entry_names.contains("std.core") && library.contains_key("std.core") {
        wildcard_queue.push("std.core".to_string());
    }

    let entry_node = match (entry_modules, entry_names.iter().next()) {
        ([_], Some(name)) if entry_names.len() == 1 => name.clone(),
        _ => "<entry>".to_string(),
    };
    for module in entry_modules {
        record_imports(&mut declarations.program, &entry_node, module);
    }

    // Process explicit imports from entry modules.
    for module in entry_modules {
        for import in &module.imports {
            let name = import.path.dotted();
            if entry_names.contains(&name) {
                declarations.program.imports.insert(name);
                continue;
            }
            let Some(lib_mod) = library.get(&name) else {
                declarations.diagnostics.push(error(
                    Code::UnknownImport,
                    import.path.span,
                    format!("unknown import `{name}`"),
                ));
                continue;
            };
            if import.items.is_empty() {
                declarations.program.imports.insert(name.clone());
                wildcard_queue.push(name);
                continue;
            }
            let mut selective_loaded = false;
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
                let Some(found) = lib_mod
                    .items
                    .iter()
                    .find(|it| item_name(it).as_deref() == Some(item_sel.name.text.as_str()))
                else {
                    declarations.diagnostics.push(unresolved(
                        item_sel.name.span,
                        &item_sel.name.text,
                        &format!("an export of `{name}`"),
                    ));
                    continue;
                };
                declarations
                    .program
                    .import_items
                    .entry(name.clone())
                    .or_default()
                    .insert(local.text.clone(), item_sel.name.text.clone());
                let rename = (local.text != item_sel.name.text).then_some(local.text.as_str());
                declarations.collect(found, &name, rename, false);
                selective_loaded = true;
            }
            if selective_loaded {
                record_imports(&mut declarations.program, &name, lib_mod);
                for dep in &lib_mod.imports {
                    wildcard_queue.push(dep.path.dotted());
                }
            }
        }
    }

    // Transitively load wildcard-imported library modules.
    while let Some(mod_name) = wildcard_queue.pop() {
        if entry_names.contains(&mod_name) || !wildcard_loaded.insert(mod_name.clone()) {
            continue;
        }
        let Some(lib_mod) = library.get(&mod_name) else {
            continue;
        };
        for item in &lib_mod.items {
            declarations.collect(item, &mod_name, None, false);
        }
        record_imports(&mut declarations.program, &mod_name, lib_mod);
        for dep in &lib_mod.imports {
            let dep_name = dep.path.dotted();
            if !wildcard_loaded.contains(&dep_name) {
                wildcard_queue.push(dep_name);
            }
        }
    }

    Resolver {
        program: &declarations.program,
        diagnostics: &mut declarations.diagnostics,
    }
    .check_program();
    (declarations.program, declarations.diagnostics)
}

fn record_imports(program: &mut ResolvedProgram, module_name: &str, module: &Module) {
    let edges = program
        .module_imports
        .entry(module_name.to_string())
        .or_default();
    for import in &module.imports {
        let target = import.path.dotted();
        if !edges.iter().any(|(t, _)| *t == target) {
            edges.push((target, import.path.span));
        }
    }
}

fn item_name(item: &Item) -> Option<String> {
    match &item.kind {
        ItemKind::Assumption { name, .. } | ItemKind::Scope { name, .. } => Some(name.dotted()),
        ItemKind::Artifact { name, .. }
        | ItemKind::Table { name, .. }
        | ItemKind::Nuisance { name, .. }
        | ItemKind::Convention { name, .. }
        | ItemKind::Bounded { name, .. }
        | ItemKind::Observable { name, .. }
        | ItemKind::Theory { name, .. }
        | ItemKind::Def(Def { name, .. })
        | ItemKind::Bridge { name, .. }
        | ItemKind::Condition { name, .. }
        | ItemKind::Claim { name, .. }
        | ItemKind::Compare { name, .. } => Some(name.text.clone()),
        ItemKind::Error => None,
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

#[derive(Default)]
struct Declarations {
    program: ResolvedProgram,
    seen_top: BTreeMap<String, Span>,
    diagnostics: Vec<Diagnostic>,
}

impl Declarations {
    fn collect(&mut self, item: &Item, origin_module: &str, alias: Option<&str>, is_entry: bool) {
        let (orig_name, name_span) = match &item.kind {
            ItemKind::Assumption { name, .. } | ItemKind::Scope { name, .. } => {
                (name.dotted(), name.span)
            }
            ItemKind::Artifact { name, .. }
            | ItemKind::Table { name, .. }
            | ItemKind::Nuisance { name, .. }
            | ItemKind::Convention { name, .. }
            | ItemKind::Bounded { name, .. }
            | ItemKind::Observable { name, .. }
            | ItemKind::Theory { name, .. }
            | ItemKind::Def(Def { name, .. })
            | ItemKind::Bridge { name, .. }
            | ItemKind::Condition { name, .. }
            | ItemKind::Claim { name, .. }
            | ItemKind::Compare { name, .. } => (name.text.clone(), name.span),
            ItemKind::Error => return,
        };
        let name = alias.map_or_else(|| orig_name.clone(), str::to_string);
        let origin = (origin_module.to_string(), orig_name);
        // Diamond import of the exact same canonical symbol from the same module is idempotent.
        if !is_entry && self.program.symbol_origins.get(&name) == Some(&origin) {
            return;
        }
        let is_first = declare(
            &mut self.seen_top,
            name.clone(),
            name_span,
            &mut self.diagnostics,
        );
        if let ItemKind::Scope { entries, .. } = &item.kind {
            self.collect_open_obligations(&name, entries, is_entry);
        }
        if !is_first {
            return;
        }
        self.program.symbol_origins.insert(name.clone(), origin);
        if is_entry && matches!(item.kind, ItemKind::Claim { .. } | ItemKind::Compare { .. }) {
            self.program.entry_obligations.insert(name.clone());
        }

        let span = item.span;
        match &item.kind {
            ItemKind::Assumption {
                kind, statement, ..
            } => {
                let kind = match kind.text.as_str() {
                    "PhysicalOntology" => AssumptionKind::PhysicalOntology,
                    "RegimeApproximation" => AssumptionKind::RegimeApproximation,
                    "CalibrationAndInstrument" => AssumptionKind::CalibrationAndInstrument,
                    "StatisticalModel" => AssumptionKind::StatisticalModel,
                    "MathematicalPremise" => AssumptionKind::MathematicalPremise,
                    _ => {
                        self.diagnostics.push(error(
                            Code::UnknownAssumptionKind,
                            kind.span,
                            format!("unknown assumption kind `{}`", kind.text),
                        ));
                        return;
                    }
                };
                self.program.assumptions.insert(
                    name.clone(),
                    ResolvedAssumption {
                        name,
                        kind,
                        statement: statement
                            .as_ref()
                            .map_or_else(String::new, |statement| statement.value.clone()),
                        span,
                        name_span,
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
                bound, assuming, ..
            } => {
                self.program.bounded.insert(
                    name.clone(),
                    ResolvedBounded {
                        name,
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
            ItemKind::Theory { members, .. } => {
                self.collect_theory(name, name_span, span, members);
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
            ItemKind::Bridge {
                theory,
                target,
                arms,
                ..
            } => {
                self.program.bridges.insert(
                    name.clone(),
                    ResolvedBridge {
                        name,
                        theory: theory.dotted(),
                        theory_span: theory.span,
                        target: target.dotted(),
                        target_span: target.span,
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
                judges,
                method,
                ..
            } => {
                self.program.claims.insert(
                    name.clone(),
                    ResolvedClaim {
                        name,
                        goal: goal.clone(),
                        judges: judges.clone(),
                        method: method.clone(),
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
                        name,
                        observed: observed.clone(),
                        model: model.clone(),
                        judges: judges.clone(),
                        method: method.clone(),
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
            ItemKind::Error => {}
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
                "LeanCertificate" => ArtifactKind::LeanCertificate,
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
        let mut artifact = ResolvedArtifact {
            name: name.clone(),
            kind,
            ty: ty.clone(),
            pins: pins.to_vec(),
            from: None,
            axes: None,
            rows: None,
            includes: Vec::new(),
            span,
            name_span,
        };
        for pin in pins {
            match &pin.node {
                Pin::From(value) => artifact.from = Some((value.clone(), pin.span)),
                Pin::Axes(path) => artifact.axes = Some(path.clone()),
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
    ) {
        let mut theory = ResolvedTheory {
            name: name.clone(),
            params: Vec::new(),
            grants: Vec::new(),
            defs: BTreeMap::new(),
            span,
            name_span,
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
                Member::Grants(paths) => theory.grants.extend_from_slice(paths),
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
        self.program.theories.insert(name, theory);
    }

    fn collect_open_obligations(
        &mut self,
        scope: &str,
        entries: &[Spanned<ScopeEntry>],
        is_entry: bool,
    ) {
        for entry in entries {
            if let ScopeEntry::Open { name, phenomenon } = &entry.node {
                let dotted = name.dotted();
                if declare(
                    &mut self.seen_top,
                    dotted.clone(),
                    name.span,
                    &mut self.diagnostics,
                ) {
                    if is_entry {
                        self.program.entry_obligations.insert(dotted.clone());
                    }
                    self.program.open_obligations.insert(
                        dotted.clone(),
                        ResolvedOpen {
                            name: dotted,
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
    Value,
    Theory,
}

type Locals<'a> = BTreeMap<&'a str, BindingKind>;

fn bind_params<'a>(locals: &mut Locals<'a>, params: &'a [Param]) {
    for param in params {
        let kind = match &param.ty {
            Type::Named { name, .. } if name.text == "Theory" => BindingKind::Theory,
            _ => BindingKind::Value,
        };
        locals.insert(&param.name.text, kind);
    }
}

fn theory_locals(theory: &ResolvedTheory) -> Locals<'_> {
    let mut locals = Locals::new();
    bind_params(&mut locals, &theory.params);
    locals.extend(
        theory
            .defs
            .keys()
            .map(|name| (name.as_str(), BindingKind::Value)),
    );
    locals
}

#[derive(Clone, Copy)]
enum Reference {
    Assumption,
    Artifact,
    AxesArtifact,
    Table,
    Indexable,
    Nuisance,
    SharedSystematic,
    Observable,
    Theory,
    Obligation,
    Lineage,
}

impl Reference {
    fn description(self) -> &'static str {
        match self {
            Self::Assumption => "an assumption",
            Self::Artifact => "an artifact",
            Self::AxesArtifact => "an Axes artifact",
            Self::Table => "a table",
            Self::Indexable => "an artifact or table",
            Self::Nuisance => "a nuisance",
            Self::SharedSystematic => "a nuisance or bounded systematic",
            Self::Observable => "an observable",
            Self::Theory => "a theory",
            Self::Obligation => "a claim, comparison, or open obligation",
            Self::Lineage => "a declared input or a `benchmark.*` tag",
        }
    }

    fn is_declared(self, program: &ResolvedProgram, name: &str) -> bool {
        match self {
            Self::Assumption => program.assumptions.contains_key(name),
            Self::Artifact => program.artifacts.contains_key(name),
            Self::AxesArtifact => program
                .artifacts
                .get(name)
                .is_some_and(|artifact| artifact.kind == ArtifactKind::Axes),
            Self::Table => program.tables.contains_key(name),
            Self::Indexable => {
                program.artifacts.contains_key(name) || program.tables.contains_key(name)
            }
            Self::Nuisance => program.nuisances.contains_key(name),
            Self::SharedSystematic => {
                program.nuisances.contains_key(name) || program.bounded.contains_key(name)
            }
            Self::Observable => program.observables.contains_key(name),
            Self::Theory => program.theories.contains_key(name),
            Self::Obligation => {
                program.claims.contains_key(name)
                    || program.compares.contains_key(name)
                    || program.open_obligations.contains_key(name)
            }
            Self::Lineage => {
                program.observables.contains_key(name)
                    || program.claims.contains_key(name)
                    || program.compares.contains_key(name)
                    || program.artifacts.contains_key(name)
                    || program.theories.contains_key(name)
                    || program.bridges.contains_key(name)
                    || program.defs.contains_key(name)
                    || program.conventions.contains_key(name)
                    || program.nuisances.contains_key(name)
                    || program.bounded.contains_key(name)
            }
        }
    }
}

struct Resolver<'a> {
    program: &'a ResolvedProgram,
    diagnostics: &'a mut Vec<Diagnostic>,
}

impl Resolver<'_> {
    fn check_program(&mut self) {
        let global = Locals::new();
        for artifact in self.program.artifacts.values() {
            if let Some(axes) = &artifact.axes {
                self.require(axes, Reference::AxesArtifact);
            }
            self.require_all(&artifact.includes, Reference::Nuisance);
        }
        for table in self.program.tables.values() {
            for cell in table.rows.iter().flat_map(|row| &row.cells) {
                self.expr(cell, &global, false);
            }
        }
        for nuisance in self.program.nuisances.values() {
            self.ty(&nuisance.ty);
            self.expr(&nuisance.prior, &global, false);
            self.require_all(&nuisance.assuming, Reference::Assumption);
        }
        for convention in self.program.conventions.values() {
            self.ty(&convention.ty);
            self.expr(&convention.value, &global, false);
        }
        for bounded in self.program.bounded.values() {
            let locals = Locals::from([
                ("delta", BindingKind::Value),
                (bounded.name.as_str(), BindingKind::Value),
            ]);
            self.expr(&bounded.bound, &locals, false);
            self.require_all(&bounded.assuming, Reference::Assumption);
        }
        for observable in self.program.observables.values() {
            self.observable(observable);
        }
        for theory in self.program.theories.values() {
            self.require_all(&theory.grants, Reference::Assumption);
            self.param_types(&theory.params);
            let locals = theory_locals(theory);
            for def in theory.defs.values() {
                self.def(def, &locals);
            }
        }
        for def in self.program.defs.values() {
            self.def(&def.def, &global);
        }
        for bridge in self.program.bridges.values() {
            self.bridge(bridge);
        }
        for condition in self.program.conditions.values() {
            self.param_types(&condition.params);
            let mut locals = Locals::new();
            bind_params(&mut locals, &condition.params);
            self.prop(&condition.body, &locals);
        }
        for claim in self.program.claims.values() {
            match &claim.goal {
                Goal::Relation {
                    subject, condition, ..
                } => {
                    self.expr(subject, &global, false);
                    self.expr(condition, &global, false);
                }
                Goal::Prop(prop) => self.prop(prop, &global),
            }
            self.judges_and_method(&claim.judges, &claim.method, &[]);
        }
        for compare in self.program.compares.values() {
            self.require_all(&compare.observed, Reference::Observable);
            self.expr(&compare.model, &global, false);
            self.judges_and_method(&compare.judges, &compare.method, &compare.observed);
        }
        for scope in self.program.scopes.values() {
            for entry in &scope.entries {
                if let ScopeEntry::Obligation { target, after } = &entry.node {
                    self.require(target, Reference::Obligation);
                    self.require_all(after, Reference::Obligation);
                }
            }
        }
    }

    fn require(&mut self, path: &Path, reference: Reference) {
        self.require_name(&path.dotted(), path.span, reference);
    }

    fn require_name(&mut self, name: &str, span: Span, reference: Reference) {
        if !reference.is_declared(self.program, name) {
            self.diagnostics
                .push(unresolved(span, name, reference.description()));
        }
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
            "Dimensionless" | "Axes" | "Table" | "Matrix" | "LeanCertificate" | "Theory"
            | "Function" => {}
            "Scalar" | "Vector" => {
                if name.text == "Vector"
                    && let Some(arg) = args.first()
                {
                    match arg {
                        TypeArg::Name(path) => self.require(path, Reference::AxesArtifact),
                        TypeArg::Unit(unit) => self.diagnostics.push(error(
                            Code::UnresolvedName,
                            unit.span,
                            "expected the name of an Axes artifact".into(),
                        )),
                    }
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

    fn param_types(&mut self, params: &[Param]) {
        for param in params {
            self.ty(&param.ty);
        }
    }

    fn def(&mut self, def: &Def, outer: &Locals<'_>) {
        self.param_types(&def.params);
        if let Some(ty) = &def.ty {
            self.ty(ty);
        }
        let mut locals = outer.clone();
        bind_params(&mut locals, &def.params);
        self.expr(&def.body, &locals, false);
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
            .chain(
                self.program
                    .bounded
                    .keys()
                    .map(|name| (name.as_str(), BindingKind::Value)),
            )
            .collect();
        for stage in &observable.stages {
            match &stage.node {
                Stage::Value(value) => self.expr(value, &global, false),
                Stage::Transform { var, body } => {
                    self.expr(
                        body,
                        &Locals::from([(var.text.as_str(), BindingKind::Value)]),
                        false,
                    );
                }
                Stage::Shared { nuisance, along } => {
                    self.require(nuisance, Reference::SharedSystematic);
                    self.expr(along, &global, false);
                }
                Stage::Bounded { name, bound, along } => {
                    let locals = Locals::from([
                        ("delta", BindingKind::Value),
                        (name.text.as_str(), BindingKind::Value),
                    ]);
                    self.expr(bound, &locals, false);
                    self.expr(along, &global, false);
                }
                Stage::Noise { model, assuming } => {
                    self.expr(model, &noise_locals, false);
                    self.require_all(assuming, Reference::Assumption);
                }
                Stage::Select {
                    mode: SelectMode::MaskCovariate,
                    predicate,
                } => {
                    self.expr(predicate, &global, true);
                }
                Stage::Select { predicate, .. } => {
                    self.expr(predicate, &Locals::from([("x", BindingKind::Value)]), false);
                }
                Stage::Conditioned {
                    requires,
                    valid_when,
                    ..
                } => {
                    self.require_all(requires, Reference::Assumption);
                    if let Some(predicate) = valid_when {
                        let locals = Locals::from([
                            ("predicted", BindingKind::Value),
                            ("fiducial", BindingKind::Value),
                        ]);
                        self.expr(predicate, &locals, false);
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
                Stage::Assuming(paths) => self.require_all(paths, Reference::Assumption),
            }
        }
    }

    fn bridge(&mut self, bridge: &ResolvedBridge) {
        self.require_name(&bridge.theory, bridge.theory_span, Reference::Theory);
        self.require_name(&bridge.target, bridge.target_span, Reference::Observable);
        check_unique(bridge.arms.iter().map(|arm| &arm.label), self.diagnostics);
        let mut outer = self
            .program
            .theories
            .get(&bridge.theory)
            .map_or_else(Locals::new, theory_locals);
        outer.extend(
            bridge
                .arms
                .iter()
                .map(|arm| (arm.label.text.as_str(), BindingKind::Value)),
        );
        for arm in &bridge.arms {
            let mut locals = outer.clone();
            locals.extend(
                arm.binders
                    .iter()
                    .map(|binder| (binder.text.as_str(), BindingKind::Value)),
            );
            self.expr(&arm.body, &locals, false);
        }
    }

    fn judges_and_method(&mut self, judges: &[Spanned<Judge>], method: &Method, observed: &[Path]) {
        let global = Locals::new();
        let blocks: Vec<_> = observed
            .iter()
            .filter(|_| method.name.text == "consistency_graph")
            .map(|p| format!("{}.chi2", p.dotted()))
            .collect();
        let accept_locals = ["chi2", "pull", "p_value", "excess"]
            .into_iter()
            .chain(blocks.iter().map(String::as_str))
            .map(|name| (name, BindingKind::Value))
            .collect();
        for judge in judges {
            match &judge.node {
                Judge::At(bindings) | Judge::Witness(bindings) => {
                    check_unique(
                        bindings.iter().map(|binding| &binding.name),
                        self.diagnostics,
                    );
                    for expr in bindings.iter().flat_map(|binding| binding.value.exprs()) {
                        self.expr(expr, &global, false);
                    }
                }
                Judge::Accept(expr) => self.expr(expr, &accept_locals, false),
                Judge::Assuming(paths) => self.require_all(paths, Reference::Assumption),
                Judge::Expect { .. } => {}
            }
        }
        if let Some(MethodArg::Path(path)) = &method.arg {
            self.require(path, Reference::Artifact);
        }
    }

    fn prop(&mut self, prop: &Prop, outer: &Locals<'_>) {
        match prop {
            Prop::Forall { var, domain, body } | Prop::Exists { var, domain, body } => {
                match domain {
                    Domain::Interval { lo, hi, .. } => {
                        self.expr(lo, outer, false);
                        self.expr(hi, outer, false);
                    }
                    Domain::Family(path) => self.require(path, Reference::Table),
                }
                let mut locals = outer.clone();
                locals.insert(&var.text, BindingKind::Value);
                self.prop(body, &locals);
            }
            Prop::Limit { var, to, lhs, rhs } => {
                self.expr(to, outer, false);
                let mut locals = outer.clone();
                locals.insert(&var.text, BindingKind::Value);
                self.expr(lhs, &locals, false);
                self.expr(rhs, &locals, false);
            }
            Prop::Invariant {
                target,
                vars,
                images,
            } => {
                self.invariant(target, vars, images, outer);
            }
            Prop::Holds(expr) => self.expr(expr, outer, false),
        }
    }

    fn invariant(&mut self, target: &Path, vars: &[Ident], images: &[Expr], outer: &Locals<'_>) {
        let dotted = target.dotted();
        let mut locals = outer.clone();
        if let Some(bridge) = self.program.bridges.get(&dotted) {
            if let Some(theory) = self.program.theories.get(&bridge.theory) {
                bind_params(&mut locals, &theory.params);
            }
        } else if let Some(theory) = self.program.theories.get(&dotted) {
            bind_params(&mut locals, &theory.params);
        } else if let Some(def) = self.program.defs.get(&dotted) {
            bind_params(&mut locals, &def.def.params);
        } else {
            self.diagnostics.push(unresolved(
                target.span,
                &dotted,
                "a bridge, definition, or theory",
            ));
        }
        for var in vars {
            if !self.is_bare_name(&var.text, &locals) {
                self.diagnostics
                    .push(unresolved(var.span, &var.text, "a name"));
            }
        }
        for image in images {
            self.expr(image, &locals, false);
        }
    }

    fn expr(&mut self, expr: &Expr, locals: &Locals<'_>, mask_covariates: bool) {
        match &expr.kind {
            ExprKind::Name(path) => {
                if !(self.is_expr_path(path, locals, false)
                    || (mask_covariates && path.segments.len() == 1))
                {
                    self.diagnostics
                        .push(unresolved(path.span, &path.dotted(), "a name"));
                }
            }
            ExprKind::Unary { operand, .. } => self.expr(operand, locals, mask_covariates),
            ExprKind::Binary { lhs, rhs, .. } => {
                self.expr(lhs, locals, mask_covariates);
                self.expr(rhs, locals, mask_covariates);
            }
            ExprKind::Chain { first, links } => {
                self.expr(first, locals, mask_covariates);
                for (_, expr) in links {
                    self.expr(expr, locals, mask_covariates);
                }
            }
            ExprKind::Call { callee, args } => {
                if !self.is_expr_path(callee, locals, true) {
                    self.diagnostics.push(unresolved(
                        callee.span,
                        &callee.dotted(),
                        "a callable name",
                    ));
                }
                for arg in args {
                    self.expr(&arg.value, locals, mask_covariates);
                }
            }
            ExprKind::Fold {
                op,
                var,
                over,
                body,
            } => {
                if !matches!(op.segments.as_slice(), [name] if FOLD_OPERATORS.contains(&name.text.as_str()))
                {
                    self.diagnostics
                        .push(unresolved(op.span, &op.dotted(), "a fold operator"));
                }
                self.expr(over, locals, mask_covariates);
                let mut locals = locals.clone();
                locals.insert(&var.text, BindingKind::Value);
                self.expr(body, &locals, mask_covariates);
            }
            ExprKind::Index { base, .. } => {
                if mask_covariates && let ExprKind::Name(path) = &base.kind {
                    self.require(path, Reference::Indexable);
                } else {
                    self.expr(base, locals, false);
                }
            }
            ExprKind::Number(_)
            | ExprKind::Quantity { .. }
            | ExprKind::Str(_)
            | ExprKind::Error => {}
        }
    }

    fn is_bare_name(&self, name: &str, locals: &Locals<'_>) -> bool {
        locals.contains_key(name)
            || self.is_callable(name)
            || PRELUDE_CONSTANTS.contains(&name)
            || self.program.artifacts.contains_key(name)
            || self.program.tables.contains_key(name)
            || self.program.nuisances.contains_key(name)
            || self.program.conventions.contains_key(name)
            || self.program.observables.contains_key(name)
    }

    fn is_callable(&self, name: &str) -> bool {
        PRELUDE_FUNCTIONS.contains(&name)
            || self.program.defs.contains_key(name)
            || self.program.theories.contains_key(name)
            || self.program.conditions.contains_key(name)
            || self.program.bridges.contains_key(name)
    }

    fn is_expr_path(&self, path: &Path, locals: &Locals<'_>, call: bool) -> bool {
        match path.segments.as_slice() {
            [name] if call => {
                locals.contains_key(name.text.as_str()) || self.is_callable(&name.text)
            }
            [name] => self.is_bare_name(&name.text, locals),
            [owner, member] => {
                if let Some(kind) = locals.get(owner.text.as_str()) {
                    return matches!(kind, BindingKind::Theory);
                }
                self.is_member(&owner.text, &member.text)
                    || (!call && self.is_bare_name(&path.dotted(), locals))
            }
            _ => !call && self.is_bare_name(&path.dotted(), locals),
        }
    }

    fn is_member(&self, owner: &str, member: &str) -> bool {
        self.program.theories.get(owner).is_some_and(|theory| {
            theory.defs.contains_key(member)
                || theory.params.iter().any(|param| param.name.text == member)
        }) || self
            .program
            .bridges
            .get(owner)
            .is_some_and(|bridge| bridge.arms.iter().any(|arm| arm.label.text == member))
            || self
                .program
                .tables
                .get(owner)
                .is_some_and(|table| table.rows.iter().any(|row| row.label.text == member))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::diag::Severity;
    use crate::syntax::parser::parse;
    use crate::syntax::span::{FileId, SourceFile};

    fn parse_module(source: &SourceFile) -> Module {
        let parsed = parse(source);
        assert!(
            parsed.diagnostics.is_empty(),
            "{}: {:?}",
            source.name,
            parsed.diagnostics
        );
        parsed.module
    }

    #[test]
    fn all_examples_resolve() {
        macro_rules! examples {
            ($($path:literal),+ $(,)?) => {
                [$(
                    ( $path, include_str!(concat!("../../examples/", $path)) ),
                )+]
            };
        }
        for (path, text) in examples![
            "cosmology/desi_bao.plumb",
            "cosmology/joint_mean.plumb",
            "cosmology/rotation_curve.plumb",
            "cosmology/sn_photometry.plumb",
            "gravity/black_hole_entropy.plumb",
            "gravity/lorentz_violation.plumb",
            "gravity/static_support.plumb",
            "particle/anomaly_cancellation.plumb",
            "particle/muon_g2.plumb",
            "particle/two_higgs_doublet.plumb",
            "quantum/bell_chsh.plumb",
            "quantum/lamb_shift.plumb",
        ] {
            let module = parse_module(&SourceFile::new(path, text));
            let (program, diagnostics) = resolve_modules(&[module]);
            assert!(diagnostics.is_empty(), "{path}: {diagnostics:?}");
            assert!(
                !program.claims.is_empty() || !program.compares.is_empty(),
                "{path}"
            );
        }
    }

    #[test]
    fn typed_name_errors_point_at_exact_spans() {
        for (name, source, code, anchor) in [
            (
                "p0120_unresolved_name.plumb",
                include_str!("../../tests/ui/typed/p0120_unresolved_name.plumb"),
                Code::UnresolvedName,
                "anchor_missing",
            ),
            (
                "p0123_unknown_assumption_kind.plumb",
                include_str!("../../tests/ui/typed/p0123_unknown_assumption_kind.plumb"),
                Code::UnknownAssumptionKind,
                "Folklore",
            ),
        ] {
            let file = SourceFile::new(name, source);
            let (_, diagnostics) = resolve_modules(&[parse_module(&file)]);
            let [diagnostic] = diagnostics.as_slice() else {
                panic!("{name}: {diagnostics:?}");
            };
            assert_eq!(diagnostic.code, code);
            let start = source.rfind(anchor).expect("fixture anchor") as u32;
            assert_eq!(
                diagnostic.primary.span,
                Span::new(file.id, start, start + anchor.len() as u32)
            );
        }
    }

    #[test]
    fn duplicate_names_keep_the_first_declaration_across_modules() {
        let first = SourceFile::with_id(
            FileId(1),
            "first.plumb",
            "scope audit.core\n  obligation result after gap\n  open gap \"Unmeasured\"\n",
        );
        let second = SourceFile::with_id(
            FileId(2),
            "second.plumb",
            "claim result : forward == 1\n  := by exact_symbolic\ndef forward := 1\ndef gap := 2\n",
        );
        let (program, diagnostics) =
            resolve_modules(&[parse_module(&first), parse_module(&second)]);
        let [diagnostic] = diagnostics.as_slice() else {
            panic!("{diagnostics:?}");
        };
        assert_eq!(diagnostic.code, Code::DuplicateDefinition);
        assert_eq!(diagnostic.severity, Severity::Error);
        assert_eq!(diagnostic.primary.span.file, second.id);
        assert_eq!(second.slice(diagnostic.primary.span), "gap");
        let [label] = diagnostic.secondary.as_slice() else {
            panic!("{diagnostic:?}");
        };
        assert_eq!(label.span.file, first.id);
        assert_eq!(first.slice(label.span), "gap");
        assert_eq!(label.text, "first declared here");
        assert_eq!(program.open_obligations["gap"].scope, "audit.core");
        assert!(!program.defs.contains_key("gap"));
    }

    #[test]
    fn invalid_imports_point_at_the_paths() {
        let file = SourceFile::new(
            "imports.plumb",
            "import std.gravity\nimport std.gravity\nimport std.unknown\n",
        );
        let (program, diagnostics) = resolve_modules(&[parse_module(&file)]);
        let [diagnostic] = diagnostics.as_slice() else {
            panic!("{diagnostics:?}");
        };
        assert_eq!(diagnostic.code, Code::UnknownImport);
        assert_eq!(file.slice(diagnostic.primary.span), "std.unknown");
        assert!(program.imports.iter().eq(["std.gravity"]));
    }

    #[test]
    fn bounded_covariance_reference_reaches_elaboration() {
        let file = SourceFile::new(
            "p0312_bounded_in_covariance.plumb",
            include_str!("../../tests/ui/typed/p0312_bounded_in_covariance.plumb"),
        );
        let (_, diagnostics) = resolve_modules(&[parse_module(&file)]);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
    }

    #[test]
    fn references_check_the_required_kind_and_qualification() {
        let file = SourceFile::new(
            "references.plumb",
            r#"
assumption math.rule : MathematicalPremise
artifact dataset : Table
  from "data/dataset.table.json"
  rows 1
  axes missing_axes
  includes math.rule

measurement measured : Vector[dataset, Dimensionless]
  value dataset["v"]
  select mask covariate place > 0 and missing_table["v"] > 0

theory concrete
  param scale : Dimensionless
condition abstract_member (T : Theory) :=
  forall row in dataset, T.value(row["v"]) == concrete.absent

compare failed : anchor_3 ~ concrete
  := by lean measured
"#,
        );
        let (program, diagnostics) = resolve_modules(&[parse_module(&file)]);
        let mut anchors: Vec<_> = diagnostics
            .iter()
            .map(|diagnostic| {
                assert_eq!(diagnostic.code, Code::UnresolvedName);
                file.slice(diagnostic.primary.span)
            })
            .collect();
        anchors.sort_unstable();
        assert_eq!(
            anchors,
            [
                "anchor_3",
                "concrete.absent",
                "dataset",
                "dataset",
                "math.rule",
                "measured",
                "missing_axes",
                "missing_table",
            ]
        );
        let dataset = &program.artifacts["dataset"];
        let (path_lit, pin_span) = dataset.from.as_ref().expect("from pin");
        assert_eq!(path_lit.value, "data/dataset.table.json");
        assert_eq!(file.slice(*pin_span), "from \"data/dataset.table.json\"");
        assert_eq!(dataset.rows.map(|(count, _)| count), Some(1));
        assert_eq!(dataset.axes.as_ref().unwrap().dotted(), "missing_axes");
        assert_eq!(dataset.includes[0].dotted(), "math.rule");
    }

    #[test]
    fn nested_duplicates_point_at_the_first_name_in_their_own_namespace() {
        let file = SourceFile::new(
            "duplicates.plumb",
            r#"
table samples (a, a)
  | row => 0, 0
  | row => 1, 1
theory candidate
  param term : Dimensionless
  def term := 0
  def other (u : Dimensionless) (u : Dimensionless) := u
def global (p : Dimensionless) (p : Dimensionless) := p
condition bound (x : Dimensionless) (x : Dimensionless) := x >= 0
"#,
        );
        let (_, diagnostics) = resolve_modules(&[parse_module(&file)]);
        let names: Vec<_> = diagnostics
            .iter()
            .map(|diagnostic| {
                assert_eq!(diagnostic.code, Code::DuplicateDefinition);
                let name = file.slice(diagnostic.primary.span);
                let [first] = diagnostic.secondary.as_slice() else {
                    panic!("{diagnostic:?}");
                };
                assert_eq!(file.slice(first.span), name);
                assert!(first.span.start < diagnostic.primary.span.start);
                name
            })
            .collect();
        assert_eq!(names, ["a", "row", "term", "u", "p", "x"]);
    }
}
