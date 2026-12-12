use super::*;
use crate::{
    ast::{BinOp, InterpolationCall, Layer, UnOp, interval_endpoints, row_columns},
    ir::{DataLeaf, Frac, SymbolId},
};

// Bare members dispatch on the child. Explicit definitions keep their
// declaring scope, but reads of ancestor parameters use the active instance.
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

// Two empirical declarations can read one column without reporting the
// same statistic. Only prune provably different reductions here. The graph
// compares the complete expressions after elaboration.
#[derive(Clone, Copy)]
enum Reduction<'a> {
    UnboundColumn,
    Cell(i32),
    Fold(Fold<'a>),
    Unknown,
}

#[derive(Clone, Copy)]
struct Fold<'a> {
    table: &'a str,
    offset: Frac,
    scale: Frac,
    // A sum of powers has a known degree. A product depends on the row count.
    degree: Option<i32>,
}

impl Fold<'_> {
    fn same_units(self, other: Self, p: &ResolvedProgram) -> bool {
        // A byte-identical mirror can declare a different column scale.
        self.table == other.table
            || matches!((p.artifacts.get(self.table), p.artifacts.get(other.table)),
                (Some(a), Some(b)) if a.options == b.options &&
                    crate::parser::type_text(&a.ty) == crate::parser::type_text(&b.ty))
    }
}

impl Reduction<'_> {
    fn may_match(self, other: Self, p: &ResolvedProgram) -> bool {
        match (self, other) {
            (Self::UnboundColumn, _) | (_, Self::UnboundColumn) => false,
            (Self::Cell(i), Self::Cell(j)) => i == j,
            (Self::Fold(a), Self::Fold(b)) => {
                a.offset == b.offset
                    && match (a.degree, b.degree) {
                        (Some(x), Some(y)) => x == y && (a.scale == b.scale || !a.same_units(b, p)),
                        _ => true,
                    }
            }
            _ => true,
        }
    }
}

fn fraction(n: &Decimal) -> Option<Frac> {
    let digits: i64 = n.digits.parse().ok()?;
    let scale = 10i64.checked_pow(n.exp10.unsigned_abs())?;
    if n.exp10 >= 0 {
        Frac::try_new(digits.checked_mul(scale)?, 1)
    } else {
        Frac::try_new(digits, scale)
    }
}

fn integer(n: &Decimal) -> Option<i32> {
    let q = fraction(n)?;
    (q.den == 1).then_some(q.num)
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
        let selected = receiver;
        let mut pending: Vec<_> = roots
            .into_iter()
            .map(|read| (selected, receiver, read))
            .collect();
        let mut seen = BTreeSet::new();
        let mut cells = BTreeSet::new();
        while let Some((instance, receiver, read)) = pending.pop() {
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
                            && cells.insert((instance, key, column, matches!(access, Access::Rows)))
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
                            pending.extend(reads.into_iter().map(|read| (instance, None, read)));
                        }
                    }
                }
                Read::Global(key) => {
                    if !seen.insert((instance, key.as_str(), None))
                        || p.defs[key].def.fixed.is_some()
                    {
                        continue;
                    }
                    if !forwards(&p.defs[key].def) {
                        visit(Input::Definition(symbol_id(p, key)));
                    }
                    if let Some(reads) = self.bindings.get(key) {
                        pending.extend(reads.values().map(|read| (instance, None, read)));
                    }
                }
                Read::Member(explicit, name) => {
                    let Some(mut receiver) = explicit.as_deref().or(receiver) else {
                        continue;
                    };
                    let Some(mut origin) = lookup.member_owner(&p.theories[receiver], name) else {
                        continue;
                    };
                    // This pass precedes rewriting imports. Resolve the parent
                    // chain in each declaring module before choosing the instance.
                    let active = [instance, selected]
                        .into_iter()
                        .flatten()
                        .find(|t| {
                            *t == receiver
                                || lookup.theory_chain(&p.theories[*t]).iter().any(|owner| {
                                    owner.name == receiver
                                        || symbol_id(p, &owner.name) == symbol_id(p, receiver)
                                })
                        })
                        .unwrap_or(receiver);
                    if !origin.defs.contains_key(name)
                        && receiver != active
                        && let Some(replacement) = lookup.member_owner(&p.theories[active], name)
                    {
                        receiver = active;
                        origin = replacement;
                    }
                    if !seen.insert((Some(active), receiver, Some(name.as_str()))) {
                        continue;
                    }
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
                    pending.extend(
                        reads
                            .into_iter()
                            .map(|read| (Some(active), Some(receiver), read)),
                    );
                }
            }
        }
        true
    }

    fn reduction<'p>(
        &self,
        p: &'p ResolvedProgram,
        key: &str,
        mut expr: &'p Expr,
    ) -> Option<Reduction<'_>> {
        let mut bindings = self.bindings.get(key)?;
        let mut scale = Frac::ONE;
        let mut offset = Frac::ZERO;
        let mut degree = Some(1);
        let mut row = None;
        let mut seen = BTreeSet::new();
        loop {
            expr = match &expr.kind {
                ExprKind::Name(path) if row.is_none() => {
                    let Read::Global(name) = bindings.get(&path.span)? else {
                        return None;
                    };
                    let def = &p.defs.get(name)?.def;
                    if def.fixed.is_some() || !def.params.is_empty() || !seen.insert(name) {
                        return None;
                    }
                    bindings = self.bindings.get(name)?;
                    &def.body
                }
                ExprKind::Binary { op, lhs, rhs } => {
                    let (inner, factor) = match (op, &lhs.kind, &rhs.kind) {
                        (BinOp::Add | BinOp::Sub, _, ExprKind::Number(n)) if row.is_none() => {
                            let shift = scale.checked_mul(fraction(n)?)?;
                            offset = if *op == BinOp::Add {
                                offset.checked_add(shift)?
                            } else {
                                offset.checked_sub(shift)?
                            };
                            (lhs, Frac::ONE)
                        }
                        (BinOp::Pow, ExprKind::Index { .. }, ExprKind::Number(n))
                            if row.is_some() =>
                        {
                            let power = integer(n).filter(|n| *n > 0)?;
                            degree = degree.map(|_| power);
                            (lhs, Frac::ONE)
                        }
                        (BinOp::Mul, ExprKind::Number(n), _) => (rhs, fraction(n)?),
                        (BinOp::Mul, _, ExprKind::Number(n)) => (lhs, fraction(n)?),
                        (BinOp::Div, _, ExprKind::Number(n)) => {
                            let q = fraction(n)?;
                            (lhs, Frac::try_new(q.den.into(), q.num.into())?)
                        }
                        _ => return None,
                    };
                    scale = scale.checked_mul(factor)?;
                    if scale.is_zero() {
                        return None;
                    }
                    inner
                }
                ExprKind::Fold {
                    op,
                    var,
                    over,
                    body,
                } if row.is_none() => {
                    match op.dotted().as_str() {
                        "sum" => {}
                        "prod" => degree = None,
                        _ => return None,
                    }
                    let ExprKind::Name(path) = &over.kind else {
                        return None;
                    };
                    let Read::Table(table, _) = bindings.get(&path.span)? else {
                        return None;
                    };
                    row = Some((table, &var.text));
                    body
                }
                ExprKind::Index { base, .. } => {
                    return match (row, &base.kind) {
                        (Some((table, var)), ExprKind::Name(path)) if matches!(path.segments.as_slice(), [name] if &name.text == var) => {
                            Some(Reduction::Fold(Fold {
                                table,
                                offset,
                                scale,
                                degree,
                            }))
                        }
                        (None, ExprKind::Name(path))
                            if matches!(bindings.get(&path.span), Some(Read::Table(..))) =>
                        {
                            Some(Reduction::UnboundColumn)
                        }
                        (None, ExprKind::RowIndex { index, .. })
                            if let ExprKind::Number(n) = &index.kind =>
                        {
                            Some(Reduction::Cell(integer(n)?))
                        }
                        _ => None,
                    };
                }
                _ => return None,
            }
        }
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
        let mut owners = BTreeMap::<_, Vec<_>>::new();
        let mut primary = BTreeMap::<_, Vec<_>>::new();
        for (key, obs) in &p.observables {
            if obs.layer == Layer::Prediction {
                continue;
            }
            let mut add = |value: &Expr| {
                let mut reads = Vec::new();
                self.expression(key, value, &mut reads);
                let mut inputs = BTreeSet::new();
                if self.walk(lookup, None, reads.iter().copied(), true, |id| {
                    inputs.insert(id);
                }) {
                    let reduction = if inputs.iter().any(|id| matches!(id, Input::Data(_))) {
                        self.reduction(p, key, value).unwrap_or(Reduction::Unknown)
                    } else {
                        Reduction::Unknown
                    };
                    primary
                        .entry(key)
                        .or_default()
                        .push((value.span, reads, reduction));
                    if selections.contains_key(lookup.module_of(key)) {
                        for id in inputs {
                            owners.entry(id).or_default().push((key, reduction));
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
        let mut attach = |key: &str, id: Input, declaration: Option<Reduction<'_>>| {
            if let Some(sources) = owners.get(&id) {
                for &(source, reduction) in sources {
                    if key == source
                        || (matches!(id, Input::Data(_))
                            && declaration.is_some_and(|value| !value.may_match(reduction, p)))
                    {
                        continue;
                    }
                    references
                        .entry(key.to_owned())
                        .or_default()
                        .insert(source.clone());
                }
            }
        };
        for key in loaded.defs.keys() {
            self.walk(lookup, None, [&Read::Global(key.clone())], false, |id| {
                attach(key, id, None)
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
                let values = primary.get(key).map_or(&[][..], Vec::as_slice);
                for (_, centre, reduction) in values {
                    self.walk(lookup, None, centre.iter().copied(), false, |id| {
                        attach(key, id, Some(*reduction));
                    });
                }
                let others = reads.iter().filter_map(|(span, read)| {
                    (!values.iter().any(|(v, _, _)| {
                        v.file == span.file && v.start <= span.start && span.end <= v.end
                    }))
                    .then_some(read)
                });
                self.walk(lookup, None, others, false, |id| attach(key, id, None));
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
            self.walk(lookup, Some(key), reads, false, |id| attach(key, id, None));
        }
    }
}
