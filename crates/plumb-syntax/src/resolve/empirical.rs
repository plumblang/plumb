use super::*;
use crate::{
    ast::{Layer, interval_endpoints},
    ir::SymbolId,
};

// A bare member in an inherited body dispatches on the child. Module names
// and explicitly qualified members were bound in the declaring scope.
enum Read {
    Global(String),
    Member(Option<String>, String),
}

#[derive(Default)]
pub(super) struct Reads(BTreeMap<String, BTreeMap<Span, Read>>);

impl Reads {
    pub(super) fn global(&mut self, item: &str, span: Span, key: &str) {
        self.0
            .entry(item.to_owned())
            .or_default()
            .insert(span, Read::Global(key.to_owned()));
    }

    pub(super) fn member(&mut self, item: &str, span: Span, receiver: Option<&str>, name: &str) {
        self.0.entry(item.to_owned()).or_default().insert(
            span,
            Read::Member(receiver.map(str::to_owned), name.to_owned()),
        );
    }

    fn expression<'a>(&'a self, item: &str, expr: &Expr, reads: &mut Vec<&'a Read>) {
        if let Some(bindings) = self.0.get(item) {
            // The resolver already distinguished qualified names from local binders.
            // Select the bound occurrences in this expression without doing name lookup again.
            let span = expr.span;
            let start = Span {
                end: span.start,
                ..span
            };
            let end = Span {
                start: span.end,
                ..span
            };
            reads.extend(bindings.range(start..end).map(|(_, read)| read));
        }
    }

    fn walk<'a>(
        &'a self,
        lookup: &Resolver<'a>,
        receiver: Option<&'a str>,
        roots: impl IntoIterator<Item = &'a Read>,
        mut visit: impl FnMut(SymbolId),
    ) {
        let p = lookup.program;
        let mut pending: Vec<_> = roots.into_iter().map(|read| (receiver, read)).collect();
        let mut seen = BTreeSet::new();
        while let Some((receiver, read)) = pending.pop() {
            match read {
                Read::Global(key) => {
                    if !seen.insert((key.as_str(), None)) || p.defs[key].def.fixed.is_some() {
                        continue;
                    }
                    visit(symbol_id(p, key));
                    if let Some(reads) = self.0.get(key) {
                        pending.extend(reads.values().map(|read| (None, read)));
                    }
                }
                Read::Member(explicit, name) => {
                    let Some(receiver) = explicit.as_deref().or(receiver) else {
                        continue;
                    };
                    if !seen.insert((receiver, Some(name.as_str()))) {
                        continue;
                    }
                    let Some(origin) = lookup.member_owner(&p.theories[receiver], name) else {
                        continue;
                    };
                    let Some(def) = origin.defs.get(name) else {
                        continue;
                    };
                    let (module, theory) = symbol_id(p, &origin.name);
                    visit((module, format!("{theory}.{name}")));
                    let mut reads = Vec::new();
                    for expr in def.expressions() {
                        self.expression(&origin.name, expr, &mut reads);
                    }
                    pending.extend(reads.into_iter().map(|read| (Some(receiver), read)));
                }
            }
        }
    }

    pub(super) fn retain_sources(
        &self,
        lookup: &Resolver<'_>,
        selections: &BTreeMap<String, Vec<usize>>,
        loaded: &ResolvedProgram,
        references: &mut References,
    ) {
        let p = lookup.program;
        let mut owners = BTreeMap::<_, BTreeSet<_>>::new();
        for (key, obs) in &p.observables {
            if obs.layer == Layer::Prediction || !selections.contains_key(lookup.module_of(key)) {
                continue;
            }
            let mut reads = Vec::new();
            for stage in &obs.stages {
                match &stage.node {
                    Stage::Value(value) => self.expression(key, value, &mut reads),
                    Stage::Noise { model, .. } => {
                        for endpoint in interval_endpoints(model) {
                            self.expression(key, endpoint, &mut reads);
                        }
                    }
                    _ => {}
                }
            }
            self.walk(lookup, None, reads, |id| {
                owners.entry(id).or_default().insert(key);
            });
        }
        if owners.is_empty() {
            return;
        }

        // A theory is collected as one declaration. Only a read of a member
        // should bring in its empirical owners, not a read of a sibling.
        let mut attach = |key: &str, id| {
            if let Some(sources) = owners.get(&id) {
                references
                    .entry(key.to_owned())
                    .or_default()
                    .extend(sources.iter().copied().cloned());
            }
        };
        for key in loaded.defs.keys() {
            self.walk(lookup, None, [&Read::Global(key.clone())], |id| {
                attach(key, id)
            });
        }
        let mut predictions = BTreeMap::<_, Vec<_>>::new();
        for (key, reads) in &self.0 {
            if let Some(theory) = p.bridges.get(key).and_then(|b| lookup.bridge_theory(b)) {
                predictions
                    .entry(symbol_id(p, &theory.name))
                    .or_default()
                    .extend(reads.values());
            } else if !p.defs.contains_key(key) && !p.theories.contains_key(key) {
                self.walk(lookup, None, reads.values(), |id| attach(key, id));
            }
        }
        // Inherited predictions and constraints execute against the receiver's overrides.
        for (key, theory) in &p.theories {
            let mut reads = Vec::new();
            for level in lookup.theory_chain(theory) {
                if let Some(arms) = predictions.get(&symbol_id(p, &level.name)) {
                    reads.extend_from_slice(arms);
                }
                for constraint in &level.constraints {
                    self.expression(&level.name, &constraint.predicate, &mut reads);
                }
                for param in &level.params {
                    if let Some((lo, hi)) = &param.bounds {
                        self.expression(&level.name, lo, &mut reads);
                        self.expression(&level.name, hi, &mut reads);
                    }
                }
            }
            self.walk(lookup, Some(key), reads, |id| attach(key, id));
        }
    }
}
