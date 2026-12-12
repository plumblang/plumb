//! Lowers each call that passes a declaration to a `Function` parameter into a call of a
//! first-order copy of the callee, so every checker reads the call as its inlined form.
//!
//! A call `h(c, x)` becomes `h[c](x)`. Name lookup finds the copy where it would find `c` and
//! `h`: a theory whose members include `c` or `h` gets its own copy, which reads them as its
//! members, and the top-level copy reads top-level definitions.

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Def, Expr, ExprKind, Ident, Path};
use crate::ir::{ResolvedDef, ResolvedProgram, ResolvedTheory};
use crate::resolve::{Visit, visit_program};
use crate::span::Span;

const MAX_COPIES: usize = 4096;

/// Parameter names of each definition with a `Function` parameter, flagged when `Function`.
type Signatures = BTreeMap<String, Vec<(String, bool)>>;

#[derive(Clone)]
enum Callable {
    /// An unqualified name: a member of the active theory, else a top-level definition.
    Member(String),
    /// A declaration reached by the same path in every theory.
    Fixed(Path),
}

#[derive(Clone)]
struct Request {
    callee: String,
    declared: bool,
    callables: Vec<Callable>,
}

pub(crate) fn specialize(program: &mut ResolvedProgram) {
    let signatures = signatures(program);
    if signatures.is_empty() {
        return;
    }
    let mut calls = Calls {
        signatures: &signatures,
        placement: None,
        requests: BTreeMap::new(),
    };
    visit_program(program, &mut calls);
    let mut done = BTreeSet::new();
    let mut copies = 0;
    while let Some((key, request)) = calls.requests.pop_first() {
        if !done.insert(key.clone()) {
            continue;
        }
        for (theory, mut def) in copies_of(program, &key, &request) {
            copies += 1;
            if copies > MAX_COPIES {
                return;
            }
            calls.placement = theory.clone();
            calls.def(&mut def);
            match theory {
                Some(theory) => {
                    let theory = program
                        .theories
                        .get_mut(&theory)
                        .expect("copies go to declared theories");
                    theory.origins.insert(key.clone(), theory.name.clone());
                    theory.defs.insert(key.clone(), def);
                }
                None => {
                    let span = program.defs[&request.callee].span;
                    program.defs.insert(key.clone(), ResolvedDef { def, span });
                }
            }
        }
    }
}

fn signatures(program: &ResolvedProgram) -> Signatures {
    let mut signatures = Signatures::new();
    let mut conflicting = BTreeSet::new();
    let defs = program
        .defs
        .iter()
        .map(|(name, def)| (name, &def.def))
        .chain(program.theories.values().flat_map(|theory| &theory.defs));
    for (name, def) in defs {
        let params: Vec<_> = def
            .params
            .iter()
            .map(|param| (param.name.text.clone(), param.ty.is_function()))
            .collect();
        if let Some(known) = signatures.get(name) {
            if *known != params {
                conflicting.insert(name.clone());
            }
        } else {
            signatures.insert(name.clone(), params);
        }
    }
    signatures.retain(|name, params| {
        !conflicting.contains(name) && params.iter().any(|(_, function)| *function)
    });
    signatures
}

struct Calls<'s> {
    signatures: &'s Signatures,
    /// The theory whose copy is being rewritten; its members are read as `theory.member`.
    placement: Option<String>,
    requests: BTreeMap<String, Request>,
}

impl Visit for Calls<'_> {
    fn path(&mut self, _: &str, _: &mut Path) {}

    fn root(&mut self, expr: &mut Expr, formals: &[String]) -> bool {
        self.expr(expr, formals, &mut Vec::new());
        true
    }
}

impl Calls<'_> {
    fn def(&mut self, def: &mut Def) {
        let mut bound: Vec<String> = def.params.iter().map(|p| p.name.text.clone()).collect();
        for expr in def.guard.iter_mut().chain([&mut def.body]) {
            self.expr(expr, &[], &mut bound);
        }
    }

    fn expr(&mut self, expr: &mut Expr, formals: &[String], bound: &mut Vec<String>) {
        each_child(expr, bound, &mut |child, bound| {
            self.expr(child, formals, bound)
        });
        self.call(expr, formals, bound);
    }

    fn call(&mut self, expr: &mut Expr, formals: &[String], bound: &[String]) {
        let ExprKind::Call { callee, args } = &mut expr.kind else {
            return;
        };
        let [head] = callee.segments.as_slice() else {
            return;
        };
        let local = |name: &str| bound.iter().chain(formals).any(|local| local == name);
        if !callee.declaration && local(&head.text) {
            return;
        }
        let Some(params) = self.signatures.get(&head.text) else {
            return;
        };
        if args.len() != params.len() {
            return;
        }
        let mut slots = vec![None; params.len()];
        let mut next = 0;
        for (index, arg) in args.iter().enumerate() {
            let slot = match &arg.name {
                Some(name) => match params.iter().position(|(param, _)| *param == name.text) {
                    Some(slot) => slot,
                    None => return,
                },
                None => {
                    while slots.get(next).is_some_and(Option::is_some) {
                        next += 1;
                    }
                    next
                }
            };
            match slots.get_mut(slot) {
                Some(entry @ None) => *entry = Some(index),
                _ => return,
            }
        }
        let mut callables = Vec::new();
        let mut taken = BTreeSet::new();
        for (slot, (_, function)) in slots.iter().zip(params) {
            if !function {
                continue;
            }
            let Some(index) = *slot else {
                return;
            };
            let ExprKind::Name(path) = &args[index].value.kind else {
                return;
            };
            let Some(callable) = self.callable(path, &local) else {
                return;
            };
            callables.push(callable);
            taken.insert(index);
        }
        let request = Request {
            callee: head.text.clone(),
            declared: callee.declaration,
            callables,
        };
        let key = key(&request);
        *callee = Path {
            declaration: false,
            segments: vec![Ident {
                text: key.clone(),
                span: head.span,
            }],
            span: callee.span,
        };
        let mut index = 0;
        args.retain(|_| {
            index += 1;
            !taken.contains(&(index - 1))
        });
        if args.is_empty() {
            expr.kind = ExprKind::Name(callee.clone());
        }
        self.requests.entry(key).or_insert(request);
    }

    fn callable(&self, path: &Path, local: &dyn Fn(&str) -> bool) -> Option<Callable> {
        match path.segments.as_slice() {
            [name] if !path.declaration => {
                (!local(&name.text)).then(|| Callable::Member(name.text.clone()))
            }
            [owner, name] if path.declaration && self.placement.as_deref() == Some(&owner.text) => {
                Some(Callable::Member(name.text.clone()))
            }
            [first, ..] if path.declaration || !local(&first.text) => Some(Callable::Fixed(Path {
                declaration: true,
                ..path.clone()
            })),
            _ => None,
        }
    }
}

fn key(request: &Request) -> String {
    let callables: Vec<String> = request
        .callables
        .iter()
        .map(|callable| match callable {
            Callable::Member(name) => name.clone(),
            Callable::Fixed(path) => {
                let segments: Vec<&str> = path.segments.iter().map(|s| s.text.as_str()).collect();
                format!("={}", segments.join("::"))
            }
        })
        .collect();
    let marker = if request.declared { "=" } else { "" };
    format!("{marker}{}[{}]", request.callee, callables.join(","))
}

fn copies_of(
    program: &ResolvedProgram,
    key: &str,
    request: &Request,
) -> Vec<(Option<String>, Def)> {
    let global = program.defs.get(&request.callee).map(|def| &def.def);
    let mut copies = Vec::new();
    let top_level = request.callables.iter().all(|callable| match callable {
        Callable::Member(name) => program.defs.contains_key(name),
        Callable::Fixed(_) => true,
    });
    if let Some(source) = global.filter(|_| top_level) {
        let callables = request
            .callables
            .iter()
            .map(|callable| match callable {
                Callable::Member(name) => declared(vec![name.clone()], source.name.span),
                Callable::Fixed(path) => path.clone(),
            })
            .collect();
        copies.push((None, copy(source, key, callables, None)));
    }
    for theory in program.theories.values() {
        let has = |name: &str| {
            theory.defs.contains_key(name) || theory.params.iter().any(|p| p.name.text == name)
        };
        let own = !request.declared && has(&request.callee);
        let reads_member = request
            .callables
            .iter()
            .any(|callable| matches!(callable, Callable::Member(name) if has(name)));
        if !own && !reads_member {
            continue;
        }
        let callables = request
            .callables
            .iter()
            .map(|callable| match callable {
                Callable::Member(name) if has(name) => {
                    declared(vec![theory.name.clone(), name.clone()], theory.span)
                }
                Callable::Member(name) => declared(vec![name.clone()], theory.span),
                Callable::Fixed(path) => path.clone(),
            })
            .collect();
        let def = match theory.defs.get(&request.callee).filter(|_| own) {
            Some(source) => copy(source, key, callables, None),
            None if own => continue,
            None => match global {
                Some(source) => copy(source, key, callables, Some(theory)),
                None => continue,
            },
        };
        copies.push((Some(theory.name.clone()), def));
    }
    copies
}

/// A path to a declaration; substitution moves it to the span it replaces.
fn declared(segments: Vec<String>, span: Span) -> Path {
    Path {
        declaration: true,
        segments: segments
            .into_iter()
            .map(|text| Ident { text, span })
            .collect(),
        span,
    }
}

/// Copies `source` without its `Function` parameters, reading each through its callable. A
/// top-level source placed in `theory` reads a top-level name its members would shadow.
fn copy(source: &Def, key: &str, callables: Vec<Path>, theory: Option<&ResolvedTheory>) -> Def {
    let mut substitute = Substitute {
        callables: BTreeMap::new(),
        shadowed: BTreeSet::new(),
    };
    let mut callables = callables.into_iter();
    let mut params = Vec::new();
    for param in &source.params {
        if param.ty.is_function() {
            let callable = callables
                .next()
                .expect("one callable per Function parameter");
            substitute
                .callables
                .insert(param.name.text.clone(), callable);
        } else {
            params.push(param.clone());
        }
    }
    if let Some(theory) = theory {
        substitute.shadowed = theory
            .defs
            .keys()
            .cloned()
            .chain(theory.params.iter().map(|p| p.name.text.clone()))
            .collect();
    }
    let mut bound: Vec<String> = params.iter().map(|p| p.name.text.clone()).collect();
    let mut def = Def {
        fixed: source.fixed.clone(),
        name: Ident {
            text: key.to_string(),
            span: source.name.span,
        },
        params,
        ty: source.ty.clone(),
        guard: source.guard.clone(),
        body: source.body.clone(),
    };
    for expr in def.guard.iter_mut().chain([&mut def.body]) {
        substitute.expr(expr, &mut bound);
    }
    def
}

struct Substitute {
    callables: BTreeMap<String, Path>,
    shadowed: BTreeSet<String>,
}

impl Substitute {
    fn expr(&mut self, expr: &mut Expr, bound: &mut Vec<String>) {
        match &mut expr.kind {
            ExprKind::Name(path) | ExprKind::Call { callee: path, .. } => self.path(path, bound),
            _ => {}
        }
        each_child(expr, bound, &mut |child, bound| self.expr(child, bound));
    }

    fn path(&self, path: &mut Path, bound: &[String]) {
        let [name] = path.segments.as_slice() else {
            return;
        };
        if path.declaration || bound.contains(&name.text) {
            return;
        }
        if let Some(callable) = self.callables.get(&name.text) {
            let span = path.span;
            *path = callable.clone();
            path.span = span;
            for segment in &mut path.segments {
                segment.span = span;
            }
        } else if self.shadowed.contains(&name.text) {
            path.declaration = true;
        }
    }
}

/// Visits each direct subexpression with the names bound around it.
fn each_child(
    expr: &mut Expr,
    bound: &mut Vec<String>,
    f: &mut dyn FnMut(&mut Expr, &mut Vec<String>),
) {
    match &mut expr.kind {
        ExprKind::Let { var, value, body } => {
            f(value, bound);
            bound.push(var.text.clone());
            f(body, bound);
            bound.pop();
        }
        ExprKind::Fold {
            var, over, body, ..
        } => {
            f(over, bound);
            bound.push(var.text.clone());
            f(body, bound);
            bound.pop();
        }
        ExprKind::Lookup {
            var,
            table,
            predicate,
            body,
        } => {
            f(table, bound);
            bound.push(var.text.clone());
            f(predicate, bound);
            f(body, bound);
            bound.pop();
        }
        ExprKind::Unary { operand, .. } => f(operand, bound),
        ExprKind::Binary { lhs, rhs, .. } => {
            f(lhs, bound);
            f(rhs, bound);
        }
        ExprKind::Chain { first, links } => {
            f(first, bound);
            for (_, link) in links {
                f(link, bound);
            }
        }
        ExprKind::Call { args, .. } => {
            for arg in args {
                f(&mut arg.value, bound);
            }
        }
        ExprKind::Deriv { body, .. } => f(body, bound),
        ExprKind::If { guard, yes, no } => {
            f(guard, bound);
            f(yes, bound);
            f(no, bound);
        }
        ExprKind::Array(items) => {
            for item in items {
                f(item, bound);
            }
        }
        ExprKind::Subscript { base, index } | ExprKind::RowIndex { table: base, index } => {
            f(base, bound);
            f(index, bound);
        }
        ExprKind::Index { base, .. } => f(base, bound),
        ExprKind::Number(_)
        | ExprKind::Quantity { .. }
        | ExprKind::Str(_)
        | ExprKind::Name(_)
        | ExprKind::Hole(_)
        | ExprKind::Error => {}
    }
}
