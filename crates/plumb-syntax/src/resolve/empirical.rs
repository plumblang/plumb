use super::*;
use crate::{
    ast::{BinOp, InterpolationCall, Layer, UnOp, interval_endpoints, row_columns},
    ir::{DataLeaf, SymbolId},
};

// A bare member in an inherited body dispatches on the child. Module names
// and explicitly qualified members were bound in the declaring scope.
enum Read {
    Global(String),
    Member(Option<String>, String),
    Operand,
    Builtin,
    Table(String, Vec<Access>),
}

enum Access {
    Whole,
    Rows,
    Column(String),
    Grid(String),
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Input {
    Definition(SymbolId),
    Data(DataLeaf),
}

// A shared conversion does not make different arguments the same reading.
// Only discard a function's own identity when dependence is certain. An
// ignored or cancelled parameter can still hide a fixed calibration.
fn forwards(def: &Def) -> bool {
    if def.params.is_empty() {
        return matches!(def.body.kind, ExprKind::Name(_));
    }
    let literal = |e: &Expr| match &e.kind {
        ExprKind::Number(n) | ExprKind::Quantity { value: n, .. } => {
            Some(n.digits.bytes().any(|d| d != b'0'))
        }
        _ => None,
    };
    let mut expr = &def.body;
    loop {
        expr = match &expr.kind {
            ExprKind::Name(path) => {
                return matches!(path.segments.as_slice(), [name]
                if def.params.iter().any(|p| p.name.text == name.text));
            }
            ExprKind::Unary {
                op: UnOp::Neg,
                operand,
            } => operand,
            ExprKind::Binary { op, lhs, rhs } => match (op, literal(lhs), literal(rhs)) {
                (BinOp::Add | BinOp::Sub, _, Some(_))
                | (BinOp::Mul | BinOp::Div, _, Some(true)) => lhs,
                (BinOp::Add | BinOp::Sub, Some(_), _) | (BinOp::Mul, Some(true), _) => rhs,
                _ => return false,
            },
            _ => return false,
        };
    }
}

#[derive(Default)]
pub(super) struct Reads {
    bindings: BTreeMap<String, BTreeMap<Span, Read>>,
    datasets: BTreeMap<String, String>,
}

impl Reads {
    pub(super) fn global(&mut self, item: &str, span: Span, key: &str) {
        self.bindings
            .entry(item.to_owned())
            .or_default()
            .insert(span, Read::Global(key.to_owned()));
    }

    pub(super) fn member(&mut self, item: &str, span: Span, receiver: Option<&str>, name: &str) {
        self.bindings.entry(item.to_owned()).or_default().insert(
            span,
            Read::Member(receiver.map(str::to_owned), name.to_owned()),
        );
    }

    pub(super) fn operand(&mut self, item: &str, span: Span) {
        self.bindings
            .entry(item.to_owned())
            .or_default()
            .insert(span, Read::Operand);
    }

    pub(super) fn builtin(&mut self, item: &str, span: Span) {
        self.bindings
            .entry(item.to_owned())
            .or_default()
            .insert(span, Read::Builtin);
    }

    pub(super) fn table(&mut self, item: &str, span: Span, key: &str) {
        self.bindings
            .entry(item.to_owned())
            .or_default()
            .insert(span, Read::Table(key.to_owned(), vec![Access::Whole]));
    }

    // The resolver has already distinguished table occurrences from local binders.
    pub(super) fn columns(&mut self, item: &str, expr: &Expr, program: &ResolvedProgram) {
        let source = match &expr.kind {
            ExprKind::Index { base, .. } => match &base.kind {
                ExprKind::RowIndex { table, .. } => table,
                _ => base,
            },
            ExprKind::Fold { over, .. } => over,
            ExprKind::Lookup { table, .. } => table,
            ExprKind::Call { args, .. } if !args.is_empty() => &args[0].value,
            _ => return,
        };
        let ExprKind::Name(path) = &source.kind else {
            return;
        };
        let Some(bindings) = self.bindings.get_mut(item) else {
            return;
        };
        if let ExprKind::Call { callee, .. } = &expr.kind
            && !matches!(bindings.get(&callee.span), Some(Read::Builtin))
        {
            return;
        }
        let Some(Read::Table(key, uses)) = bindings.get_mut(&path.span) else {
            return;
        };
        let column = |name: &str| Access::Column(name.to_owned());
        *uses = match &expr.kind {
            ExprKind::Index { column: label, .. } => vec![column(&label.value)],
            ExprKind::Fold { var, body, .. } => {
                let names = row_columns(&var.text, [body.as_ref()]);
                if names.is_empty() {
                    vec![Access::Rows]
                } else {
                    names.into_iter().map(column).collect()
                }
            }
            ExprKind::Lookup {
                var,
                predicate,
                body,
                ..
            } => row_columns(&var.text, [predicate.as_ref(), body.as_ref()])
                .into_iter()
                .map(column)
                .collect(),
            ExprKind::Call { callee, args } => {
                let [name] = callee.segments.as_slice() else {
                    return;
                };
                if name.text == "len"
                    && args.len() == 1
                    && (program.tables.contains_key(key)
                        || program
                            .artifacts
                            .get(key)
                            .is_some_and(ResolvedArtifact::is_table))
                {
                    Vec::new()
                } else if let Some(call) = InterpolationCall::parse(&name.text, args) {
                    vec![
                        Access::Grid(call.x_column.to_owned()),
                        column(call.y_column),
                    ]
                } else {
                    return;
                }
            }
            _ => unreachable!(),
        };
    }

    fn expression<'a>(&'a self, item: &str, expr: &Expr, reads: &mut Vec<&'a Read>) {
        if let Some(bindings) = self.bindings.get(item) {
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
        declaring: bool,
        mut visit: impl FnMut(Input),
    ) -> bool {
        let p = lookup.program;
        let mut pending: Vec<_> = roots.into_iter().map(|read| (receiver, read)).collect();
        let mut seen = BTreeSet::new();
        let mut cells = BTreeSet::new();
        while let Some((receiver, read)) = pending.pop() {
            match read {
                Read::Operand if declaring => return false,
                Read::Operand | Read::Builtin => {}
                Read::Table(key, uses) => {
                    for access in uses {
                        let column = match access {
                            Access::Grid(_) if declaring => continue,
                            Access::Grid(col) | Access::Column(col) => Some(col.as_str()),
                            Access::Whole | Access::Rows => None,
                        };
                        if let Some(sha) = self.datasets.get(key) {
                            visit(Input::Data(match column {
                                Some(column) => DataLeaf::TableColumn {
                                    artifact_sha256: sha.clone(),
                                    column: column.to_owned(),
                                },
                                None => DataLeaf::TableWhole {
                                    artifact_sha256: sha.clone(),
                                },
                            }));
                        } else if let Some(table) = p.tables.get(key)
                            && cells.insert((key, column, matches!(access, Access::Rows)))
                        {
                            visit(Input::Data(DataLeaf::LiteralTable {
                                table: symbol_id(p, key),
                                column: column.map(str::to_owned),
                            }));
                            if matches!(access, Access::Rows) {
                                continue;
                            }
                            let mut reads = Vec::new();
                            for cell in table.cells(column) {
                                self.expression(key, cell, &mut reads);
                            }
                            pending.extend(reads.into_iter().map(|read| (None, read)));
                        }
                    }
                }
                Read::Global(key) => {
                    if !seen.insert((key.as_str(), None)) || p.defs[key].def.fixed.is_some() {
                        continue;
                    }
                    if !forwards(&p.defs[key].def) {
                        visit(Input::Definition(symbol_id(p, key)));
                    }
                    if let Some(reads) = self.bindings.get(key) {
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
                    if !forwards(def) {
                        let (module, theory) = symbol_id(p, &origin.name);
                        visit(Input::Definition((module, format!("{theory}.{name}"))));
                    }
                    let mut reads = Vec::new();
                    for expr in def.expressions() {
                        self.expression(&origin.name, expr, &mut reads);
                    }
                    pending.extend(reads.into_iter().map(|read| (Some(receiver), read)));
                }
            }
        }
        true
    }

    pub(super) fn retain_sources(
        &mut self,
        lookup: &Resolver<'_>,
        selections: &BTreeMap<String, Vec<usize>>,
        loaded: &ResolvedProgram,
        references: &mut References,
        artifacts: ArtifactLookup<'_>,
    ) {
        let p = lookup.program;
        for binding in self.bindings.values().flat_map(|b| b.values()) {
            if let Read::Table(key, uses) = binding
                && !uses.is_empty()
                && !self.datasets.contains_key(key)
                && let Some(artifact) = p.artifacts.get(key)
                && artifact.kind != ArtifactKind::Axes
                && let Some(dataset) = artifacts.dataset(lookup.module_of(key), artifact)
            {
                self.datasets.insert(key.clone(), dataset);
            }
        }
        let mut owners = BTreeMap::<_, BTreeSet<_>>::new();
        let mut primary = BTreeMap::<_, Vec<Span>>::new();
        for (key, obs) in &p.observables {
            if obs.layer == Layer::Prediction {
                continue;
            }
            let mut add = |value: &Expr| {
                let mut reads = Vec::new();
                self.expression(key, value, &mut reads);
                let mut inputs = BTreeSet::new();
                if self.walk(lookup, None, reads, true, |id| {
                    inputs.insert(id);
                }) {
                    primary.entry(key).or_default().push(value.span);
                    if selections.contains_key(lookup.module_of(key)) {
                        for id in inputs {
                            owners.entry(id).or_default().insert(key);
                        }
                    }
                }
            };
            for stage in &obs.stages {
                match &stage.node {
                    Stage::Value(value) => add(value),
                    Stage::Noise { model, .. } => interval_endpoints(model).for_each(&mut add),
                    _ => {}
                }
            }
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
            self.walk(lookup, None, [&Read::Global(key.clone())], false, |id| {
                attach(key, id)
            });
        }
        let mut predictions = BTreeMap::<_, Vec<_>>::new();
        for (key, reads) in &self.bindings {
            if let Some(theory) = p.bridges.get(key).and_then(|b| lookup.bridge_theory(b)) {
                predictions
                    .entry(symbol_id(p, &theory.name))
                    .or_default()
                    .extend(reads.values());
            } else if !p.defs.contains_key(key)
                && !p.theories.contains_key(key)
                && !p.tables.contains_key(key)
            {
                // Two stochastic reductions can share a channel. Only a
                // deterministic read projects the column's empirical owner.
                if let Some(spans) = primary.get(key) {
                    let (centres, others): (Vec<_>, Vec<_>) =
                        reads.iter().partition(|(span, _)| {
                            spans.iter().any(|v| {
                                v.file == span.file && v.start <= span.start && span.end <= v.end
                            })
                        });
                    self.walk(
                        lookup,
                        None,
                        centres.into_iter().map(|(_, r)| r),
                        false,
                        |id| {
                            if matches!(id, Input::Definition(_)) {
                                attach(key, id)
                            }
                        },
                    );
                    self.walk(
                        lookup,
                        None,
                        others.into_iter().map(|(_, r)| r),
                        false,
                        |id| attach(key, id),
                    );
                } else {
                    self.walk(lookup, None, reads.values(), false, |id| attach(key, id));
                }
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
            self.walk(lookup, Some(key), reads, false, |id| attach(key, id));
        }
    }
}
