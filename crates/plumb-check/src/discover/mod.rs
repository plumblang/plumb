//! Structural search across separately resolved modules. Nothing here authorises a grant,
//! selects a referee, or supplies evidence to the checker.
use plumb_syntax::ast::{
    ItemKind, Layer, Module, Path, ScopeEntry, Stage, Type, TypeArg, expression_names,
};
use plumb_syntax::diag::Severity;
use plumb_syntax::ir::{ResolvedObservable, ResolvedProgram, SymbolId, symbol_id};
use plumb_syntax::resolve::ENTRY;
use plumb_syntax::span::{SourceFile, Span};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};

mod routes;
mod search;
pub use routes::Route;
pub use search::{Query, Report, discover};

type Names = BTreeSet<String>;

#[derive(Default)]
pub struct Sources {
    pub entry: String,
    pub modules: BTreeMap<String, Module>,
    pub files: BTreeMap<String, SourceFile>,
    pub axes: BTreeMap<SymbolId, (Names, String)>,
    pub std_lock_sha256: String,
}

#[derive(Clone, Debug, Serialize)]
pub struct Location {
    pub file: String,
    pub line: u32,
}

#[derive(Serialize)]
pub struct Quantity {
    pub location: Location,
    pub unit: String,
    pub coordinates: Vec<String>,
    pub description: String,
}

#[derive(Serialize)]
pub struct Premise {
    pub location: Location,
    pub kind: &'static str,
    pub statement: String,
}

#[derive(Clone, Debug, Serialize)]
pub struct Rule {
    pub id: String,
    pub location: Location,
    pub inputs: Names,
    pub output: String,
    pub expression: String,
    pub requires: Names,
    pub grants: Names,
    pub validity: Vec<String>,
}

#[derive(Clone, Debug, Serialize)]
pub struct Response {
    pub kind: plumb_domain::goals::ResponseKind,
    pub scope: String,
    pub name: String,
    pub inputs: Names,
    pub output: String,
    pub requires: Names,
    pub question: String,
    pub location: Location,
}

#[derive(Default, Clone, Debug, Serialize)]
pub struct Scope {
    pub members: Names,
    pub checks: BTreeMap<String, Names>,
    pub open: BTreeMap<String, String>,
}

#[derive(Clone, Debug, Serialize)]
pub struct Observation {
    pub id: String,
    pub location: Location,
    pub kind: &'static str,
    pub roles: Names,
    pub requires: Names,
    pub assumes: Names,
    pub conditions: Names,
    pub sources: Names,
    pub shared: Names,
    pub blocks: Names,
    pub in_program: bool,
}

#[derive(Default)]
struct Index {
    roles: BTreeMap<String, Quantity>,
    premises: BTreeMap<String, Premise>,
    observations: BTreeMap<String, Observation>,
    scopes: BTreeMap<String, Scope>,
    rules: BTreeMap<String, Vec<Rule>>,
    predictions: BTreeMap<String, Names>,
    responses: Vec<Response>,
    warnings: Names,
}

struct Context<'a> {
    module: &'a str,
    source: &'a SourceFile,
    p: &'a ResolvedProgram,
}

impl Context<'_> {
    fn symbol(&self, name: &str) -> SymbolId {
        let (owner, name) = symbol_id(self.p, name);
        (
            if owner == ENTRY {
                self.module.to_owned()
            } else {
                owner
            },
            name,
        )
    }

    fn id(&self, name: &str) -> String {
        let (owner, name) = self.symbol(name);
        format!("{owner}::{name}")
    }

    fn ids(&self, paths: &[Path]) -> Names {
        paths.iter().map(|path| self.id(&path.dotted())).collect()
    }

    fn location(&self, span: Span) -> Location {
        Location {
            file: self.source.name.clone(),
            line: self.source.line_col(span.start).0,
        }
    }

    fn observation(
        &self,
        obs: &ResolvedObservable,
        sources: &Sources,
        warnings: &mut Names,
    ) -> Observation {
        let mut row = Observation {
            id: self.id(&obs.name),
            location: self.location(obs.span),
            kind: obs.layer.keyword(),
            roles: Names::new(),
            requires: Names::new(),
            assumes: Names::new(),
            conditions: Names::new(),
            sources: Names::new(),
            shared: Names::new(),
            blocks: Names::new(),
            in_program: false,
        };
        if let Type::Named { name, args, .. } = &obs.ty
            && let Some(TypeArg::Name(first)) = args.first()
        {
            let key = first.dotted();
            match name.text.as_str() {
                "Scalar" => {
                    row.roles.insert(self.id(&key));
                }
                "Vector" => {
                    if let Some((labels, _)) = sources.axes.get(&self.symbol(&key)) {
                        for label in labels {
                            match self.p.axes_role(label) {
                                Ok(key) => {
                                    row.roles.insert(self.id(key));
                                }
                                Err(e) => {
                                    warnings.insert(format!(
                                        "{}: axis role {label} could not be resolved ({e:?})",
                                        row.id
                                    ));
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        if row.roles.is_empty() {
            warnings.insert(format!("{}: no declared observation roles found", row.id));
        }
        // Follow explicit origins and value references. A shared source is a warning,
        // never a proof of independence when the intersection is empty.
        let mut pending = BTreeSet::from([obs.name.clone()]);
        let mut seen = Names::new();
        while let Some(name) = pending.pop_first() {
            if !seen.insert(name.clone()) {
                continue;
            }
            if name != obs.name {
                row.sources.insert(self.id(&name));
            }
            let Some(parent) = self.p.observables.get(&name) else {
                continue;
            };
            for stage in &parent.stages {
                match &stage.node {
                    Stage::Conditioned { on, requires, .. } => {
                        row.conditions.insert(on.text.clone());
                        row.requires.extend(self.ids(requires));
                    }
                    Stage::Assuming(paths)
                    | Stage::NoNoise(paths)
                    | Stage::Noise {
                        assuming: paths, ..
                    } => {
                        row.assumes.extend(self.ids(paths));
                    }
                    Stage::DerivedFrom(paths) => pending.extend(paths.iter().map(Path::dotted)),
                    Stage::Shared { nuisance, .. } => {
                        row.shared.insert(self.id(&nuisance.dotted()));
                    }
                    Stage::Value(expr) => {
                        expression_names(expr, &mut vec![], false, &mut |path, _| {
                            let k = path.dotted();
                            if self.p.observables.contains_key(&k)
                                || self.p.artifacts.contains_key(&k)
                                || self.p.tables.contains_key(&k)
                            {
                                pending.insert(k);
                            }
                        });
                    }
                    _ => {}
                }
            }
        }
        row
    }
}

impl Index {
    fn read(sources: &Sources, scope: Option<&str>) -> Result<Self, String> {
        let mut index = Self::default();
        let mut loaded = Names::new();
        for (module, ast) in &sources.modules {
            let entry = *module == sources.entry;
            if !entry
                && !ast.items.iter().any(|i| {
                    matches!(
                        i.kind,
                        ItemKind::Rule { .. }
                            | ItemKind::Observable { .. }
                            | ItemKind::Scope { .. }
                            | ItemKind::Role { .. }
                            | ItemKind::Assumption { .. }
                    )
                })
            {
                continue;
            }
            let source = &sources.files[module];
            let resolve = |scope| {
                crate::resolve_for_authoring(
                    std::slice::from_ref(ast),
                    &sources.modules,
                    &BTreeSet::from([module.clone()]),
                    scope,
                )
            };
            let (mut program, mut diags) = resolve(None);
            if entry && scope.is_some() && diags.iter().any(|d| d.severity == Severity::Error) {
                (program, diags) = resolve(scope);
            }
            if let Some(d) = diags.iter().find(|d| d.severity == Severity::Error) {
                let error = format!("{module}: {} {}", d.code.as_str(), d.message);
                if entry {
                    return Err(error);
                }
                index.warnings.insert(format!("Skipped {error}"));
                continue;
            }
            let ctx = Context {
                module,
                source,
                p: &program,
            };
            let local = |span: Span| span.file == source.id;
            for role in program.roles.values().filter(|r| local(r.span)) {
                index.roles.insert(
                    ctx.id(&role.name),
                    Quantity {
                        location: ctx.location(role.name_span),
                        unit: plumb_syntax::parser::type_text(&role.ty),
                        coordinates: role
                            .coordinates
                            .iter()
                            .map(|c| ctx.id(&c.role.dotted()))
                            .collect(),
                        description: role.doc.clone(),
                    },
                );
            }
            for assumption in program.assumptions.values().filter(|a| local(a.span)) {
                index.premises.insert(
                    ctx.id(&assumption.name),
                    Premise {
                        location: ctx.location(assumption.name_span),
                        kind: assumption.kind.as_str(),
                        statement: assumption.statement.clone(),
                    },
                );
            }
            for rule in program.reductions.values().filter(|r| local(r.span)) {
                for arm in &rule.arms {
                    let output = ctx.id(&arm.label.dotted());
                    index.rules.entry(output.clone()).or_default().push(Rule {
                        id: ctx.id(&rule.name),
                        location: ctx.location(rule.span),
                        inputs: ctx.ids(&rule.inputs),
                        output,
                        expression: source.slice(arm.body.span).into(),
                        requires: ctx.ids(&rule.requires),
                        grants: ctx.ids(&rule.grants),
                        validity: rule
                            .valid_when
                            .iter()
                            .map(|expr| source.slice(expr.span).into())
                            .collect(),
                    });
                }
            }
            for obs in program.observables.values() {
                if entry {
                    loaded.insert(ctx.id(&obs.name));
                }
                if !local(obs.span)
                    || obs.layer == Layer::Prediction
                    || !obs.stages.iter().any(|s| matches!(s.node, Stage::Value(_)))
                {
                    continue;
                }
                let row = ctx.observation(obs, sources, &mut index.warnings);
                index.observations.insert(row.id.clone(), row);
            }
            for scope in program.scopes.values().filter(|s| local(s.span)) {
                let mut group = Scope {
                    members: program
                        .scope_closure(&scope.name)
                        .into_iter()
                        .map(str::to_owned)
                        .collect(),
                    ..Scope::default()
                };
                for e in &scope.entries {
                    match &e.node {
                        ScopeEntry::AuditBlock { name, observed, .. } => {
                            group
                                .checks
                                .insert(scope.block_id(&name.text), ctx.ids(observed));
                        }
                        ScopeEntry::Obligation { target, .. } => {
                            if let Some(c) = program.compares.get(&target.dotted()) {
                                group.checks.insert(target.dotted(), ctx.ids(&c.observed));
                            }
                        }
                        ScopeEntry::Open {
                            name,
                            response,
                            phenomenon,
                        } => {
                            if let Some(r) = response {
                                index.responses.push(Response {
                                    kind: r.kind,
                                    scope: scope.name.clone(),
                                    name: name.dotted(),
                                    inputs: ctx.ids(&r.inputs),
                                    output: ctx.id(&r.output.dotted()),
                                    requires: ctx.ids(&r.requires),
                                    question: phenomenon.value.clone(),
                                    location: ctx.location(e.span),
                                });
                            }
                            group
                                .open
                                .insert(scope.block_id(&name.dotted()), phenomenon.value.clone());
                        }
                        _ => {}
                    }
                }
                if index.scopes.insert(scope.name.clone(), group).is_some() {
                    return Err(format!("ambiguous scope `{}` in catalogue", scope.name));
                }
            }
            if entry {
                for t in program.theories.values().filter(|t| local(t.span)) {
                    let outputs = index.predictions.entry(t.name.clone()).or_default();
                    for ancestor in program.theory_chain(t) {
                        for b in plumb_evaluate::roles::bridges_of(&program, ancestor) {
                            outputs.extend(ctx.ids(&b.targets));
                        }
                    }
                }
            }
        }
        for id in loaded {
            if let Some(obs) = index.observations.get_mut(&id) {
                obs.in_program = true;
            }
        }
        for scope in index.scopes.values() {
            for (block, observed) in &scope.checks {
                for id in observed {
                    if let Some(obs) = index.observations.get_mut(id) {
                        obs.blocks.insert(block.clone());
                    }
                }
            }
        }
        Ok(index)
    }
}
