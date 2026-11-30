use crate::syntax::ast::{Domain, Expr, ExprKind, Goal, Judge, Path, Prop, ScopeEntry, Stage};
use crate::syntax::diag::{Code, Diagnostic, Label};
use crate::syntax::ir::{
    ArtifactKind, ElaboratedProgram, LoadedArtifact, ResolvedBridge, ResolvedCompare,
    ResolvedProgram, ResolvedTheory,
};
use crate::syntax::span::Span;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Node {
    Module(String),
    Def(String),
    Convention(String),
    TheoryDef(String, String),
    BridgeArm(String, String),
    Observable(String),
    Obligation(String),
}

impl Node {
    fn describe(&self) -> String {
        match self {
            Node::Module(m) => format!("module `{m}`"),
            Node::Def(d) => format!("def `{d}`"),
            Node::Convention(c) => format!("convention `{c}`"),
            Node::TheoryDef(t, d) => format!("def `{t}.{d}`"),
            Node::BridgeArm(b, a) => format!("bridge arm `{b}.{a}`"),
            Node::Observable(o) => format!("observable `{o}`"),
            Node::Obligation(o) => format!("obligation `{o}`"),
        }
    }
}

/// What a free name in an expression refers to, in the evaluator's lookup order.
pub(crate) enum Target<'p> {
    Node(Node),
    Artifact(&'p str),
    InlineTable(&'p str),
    Theory(&'p ResolvedTheory),
    Bridge(&'p ResolvedBridge),
    Condition(&'p str),
    Shared(&'p str),
}

#[derive(Clone, Copy, Default)]
pub(crate) struct Lexical<'p> {
    pub(crate) theory: Option<&'p ResolvedTheory>,
    pub(crate) bridge: Option<&'p ResolvedBridge>,
}

pub(crate) fn resolve<'p>(
    p: &'p ResolvedProgram,
    lex: Lexical<'p>,
    path: &Path,
) -> Option<Target<'p>> {
    match path.segments.as_slice() {
        [seg] => {
            let n = seg.text.as_str();
            if let Some(t) = lex.theory {
                if t.params.iter().any(|param| param.name.text == n) {
                    return None;
                }
                if t.defs.contains_key(n) {
                    return Some(Target::Node(Node::TheoryDef(t.name.clone(), n.into())));
                }
            }
            if let Some(b) = lex.bridge
                && b.arms.iter().any(|a| a.label.text == n)
            {
                return Some(Target::Node(Node::BridgeArm(b.name.clone(), n.into())));
            }
            resolve_global(p, n)
        }
        [owner, member] => {
            if let Some(t) = p.theories.get(&owner.text)
                && t.defs.contains_key(&member.text)
            {
                return Some(Target::Node(Node::TheoryDef(
                    owner.text.clone(),
                    member.text.clone(),
                )));
            }
            if let Some(b) = p.bridges.get(&owner.text)
                && b.arms.iter().any(|a| a.label.text == member.text)
            {
                return Some(Target::Node(Node::BridgeArm(
                    owner.text.clone(),
                    member.text.clone(),
                )));
            }
            if let Some((name, _)) = p.tables.get_key_value(&owner.text) {
                return Some(Target::InlineTable(name));
            }
            resolve_global(p, &path.dotted())
        }
        _ => resolve_global(p, &path.dotted()),
    }
}

pub(crate) fn resolve_global<'p>(p: &'p ResolvedProgram, n: &str) -> Option<Target<'p>> {
    if p.defs.contains_key(n) {
        Some(Target::Node(Node::Def(n.into())))
    } else if p.conventions.contains_key(n) {
        Some(Target::Node(Node::Convention(n.into())))
    } else if p.observables.contains_key(n) {
        Some(Target::Node(Node::Observable(n.into())))
    } else if p.claims.contains_key(n) || p.compares.contains_key(n) {
        Some(Target::Node(Node::Obligation(n.into())))
    } else if let Some((name, _)) = p.artifacts.get_key_value(n) {
        Some(Target::Artifact(name))
    } else if let Some((name, _)) = p.tables.get_key_value(n) {
        Some(Target::InlineTable(name))
    } else if let Some(t) = p.theories.get(n) {
        Some(Target::Theory(t))
    } else if let Some(b) = p.bridges.get(n) {
        Some(Target::Bridge(b))
    } else if let Some((name, _)) = p.conditions.get_key_value(n) {
        Some(Target::Condition(name))
    } else if let Some((name, _)) = p.nuisances.get_key_value(n) {
        Some(Target::Shared(name))
    } else {
        p.bounded
            .get_key_value(n)
            .map(|(name, _)| Target::Shared(name))
    }
}

/// Calls `f` with every name in `e` not bound by `locals`, plus the column when it is indexed.
pub(crate) fn free_names<'e>(
    e: &'e Expr,
    locals: &mut Vec<&'e str>,
    f: &mut impl FnMut(&'e Path, Option<&'e str>),
) {
    let bound = |path: &Path, locals: &[&str]| {
        path.segments
            .first()
            .is_some_and(|s| locals.contains(&s.text.as_str()))
    };
    match &e.kind {
        ExprKind::Name(path) => {
            if !bound(path, locals) {
                f(path, None);
            }
        }
        ExprKind::Call { callee, args } => {
            if !bound(callee, locals) {
                f(callee, None);
            }
            for arg in args {
                free_names(&arg.value, locals, f);
            }
        }
        ExprKind::Unary { operand, .. } => free_names(operand, locals, f),
        ExprKind::Binary { lhs, rhs, .. } => {
            free_names(lhs, locals, f);
            free_names(rhs, locals, f);
        }
        ExprKind::Chain { first, links } => {
            free_names(first, locals, f);
            for (_, rhs) in links {
                free_names(rhs, locals, f);
            }
        }
        ExprKind::Fold {
            var, over, body, ..
        } => {
            free_names(over, locals, f);
            locals.push(&var.text);
            free_names(body, locals, f);
            locals.pop();
        }
        ExprKind::Index { base, column } => match &base.kind {
            ExprKind::Name(path) if !bound(path, locals) => f(path, Some(&column.value)),
            _ => free_names(base, locals, f),
        },
        ExprKind::Number(_) | ExprKind::Quantity { .. } | ExprKind::Str(_) | ExprKind::Error => {}
    }
}

pub(crate) fn prop_exprs<'e>(
    prop: &'e Prop,
    locals: &mut Vec<&'e str>,
    f: &mut impl FnMut(&'e Expr, &[&'e str]),
) {
    match prop {
        Prop::Forall { var, domain, body } | Prop::Exists { var, domain, body } => {
            if let Domain::Interval { lo, hi, .. } = domain {
                f(lo, locals);
                f(hi, locals);
            }
            locals.push(&var.text);
            prop_exprs(body, locals, f);
            locals.pop();
        }
        Prop::Limit { var, to, lhs, rhs } => {
            f(to, locals);
            locals.push(&var.text);
            f(lhs, locals);
            f(rhs, locals);
            locals.pop();
        }
        Prop::Invariant { vars, images, .. } => {
            let depth = locals.len();
            locals.extend(vars.iter().map(|v| v.text.as_str()));
            for image in images {
                f(image, locals);
            }
            locals.truncate(depth);
        }
        Prop::Holds(e) => f(e, locals),
    }
}

// ---------------------------------------------------------------------------
// Structural cycles
// ---------------------------------------------------------------------------

#[derive(Default)]
struct Edges {
    out: BTreeMap<Node, Vec<(Node, Span)>>,
}

impl Edges {
    fn add(&mut self, from: &Node, to: Node, span: Span) {
        let list = self.out.entry(from.clone()).or_default();
        if !list.iter().any(|(t, _)| *t == to) {
            list.push((to, span));
        }
    }

    fn expr<'p>(
        &mut self,
        p: &'p ResolvedProgram,
        from: &Node,
        lex: Lexical<'p>,
        e: &'p Expr,
        locals: &[&'p str],
    ) {
        let mut locals = locals.to_vec();
        let mut found = Vec::new();
        free_names(e, &mut locals, &mut |path, _| {
            if let Some(Target::Node(n)) = resolve(p, lex, path) {
                found.push((n, path.span));
            }
        });
        for (n, span) in found {
            self.add(from, n, span);
        }
    }

    fn judges<'p>(
        &mut self,
        p: &'p ResolvedProgram,
        from: &Node,
        judges: &'p [crate::syntax::span::Spanned<Judge>],
    ) {
        for judge in judges {
            if let Judge::At(bindings) | Judge::Witness(bindings) = &judge.node {
                for e in bindings.iter().flat_map(|b| b.value.exprs()) {
                    self.expr(p, from, Lexical::default(), e, &[]);
                }
            }
        }
    }
}

fn structural_edges(p: &ResolvedProgram) -> Edges {
    let mut g = Edges::default();
    let none = Lexical::default();
    for (module, imports) in &p.module_imports {
        let from = Node::Module(module.clone());
        g.out.entry(from.clone()).or_default();
        for (target, span) in imports {
            g.add(&from, Node::Module(target.clone()), *span);
        }
    }
    for (name, d) in &p.defs {
        let params: Vec<&str> = d.def.params.iter().map(|x| x.name.text.as_str()).collect();
        g.expr(p, &Node::Def(name.clone()), none, &d.def.body, &params);
    }
    for (name, c) in &p.conventions {
        g.expr(p, &Node::Convention(name.clone()), none, &c.value, &[]);
    }
    for (tname, t) in &p.theories {
        let lex = Lexical {
            theory: Some(t),
            bridge: None,
        };
        for (dname, def) in &t.defs {
            let params: Vec<&str> = def.params.iter().map(|x| x.name.text.as_str()).collect();
            let from = Node::TheoryDef(tname.clone(), dname.clone());
            g.expr(p, &from, lex, &def.body, &params);
        }
    }
    for (bname, b) in &p.bridges {
        let lex = Lexical {
            theory: p.theories.get(&b.theory),
            bridge: Some(b),
        };
        for arm in &b.arms {
            let binders: Vec<&str> = arm.binders.iter().map(|x| x.text.as_str()).collect();
            let from = Node::BridgeArm(bname.clone(), arm.label.text.clone());
            g.expr(p, &from, lex, &arm.body, &binders);
        }
    }
    for (oname, obs) in &p.observables {
        let from = Node::Observable(oname.clone());
        for stage in &obs.stages {
            match &stage.node {
                Stage::Value(e) => g.expr(p, &from, none, e, &[]),
                Stage::Transform { var, body } => g.expr(p, &from, none, body, &[&var.text]),
                Stage::Shared { along, .. } => g.expr(p, &from, none, along, &[]),
                Stage::Bounded { name, bound, along } => {
                    g.expr(p, &from, none, bound, &["delta", &name.text]);
                    g.expr(p, &from, none, along, &[]);
                }
                Stage::Noise { model, .. } => g.expr(p, &from, none, model, &[]),
                Stage::Select { predicate, .. } => g.expr(p, &from, none, predicate, &["x"]),
                Stage::DerivedFrom(paths) => {
                    for path in paths {
                        if let Some(Target::Node(n)) = resolve_global(p, &path.dotted()) {
                            g.add(&from, n, path.span);
                        }
                    }
                }
                Stage::Conditioned { .. } | Stage::Assuming(_) => {}
            }
        }
    }
    for (cname, cmp) in &p.compares {
        let from = Node::Obligation(cname.clone());
        for path in &cmp.observed {
            if p.observables.contains_key(&path.dotted()) {
                g.add(&from, Node::Observable(path.dotted()), path.span);
            }
        }
        g.expr(p, &from, none, &cmp.model, &[]);
        g.judges(p, &from, &cmp.judges);
    }
    for (cname, claim) in &p.claims {
        let from = Node::Obligation(cname.clone());
        match &claim.goal {
            Goal::Relation {
                subject, condition, ..
            } => {
                g.expr(p, &from, none, subject, &[]);
                g.expr(p, &from, none, condition, &[]);
            }
            Goal::Prop(prop) => {
                let mut found = Vec::new();
                prop_exprs(prop, &mut Vec::new(), &mut |e, locals| {
                    found.push((e, locals.to_vec()))
                });
                for (e, locals) in found {
                    g.expr(p, &from, none, e, &locals);
                }
            }
        }
        g.judges(p, &from, &claim.judges);
    }
    for scope in p.scopes.values() {
        for entry in &scope.entries {
            if let ScopeEntry::Obligation { target, after } = &entry.node {
                let from = Node::Obligation(target.dotted());
                for dep in after {
                    g.add(&from, Node::Obligation(dep.dotted()), dep.span);
                }
            }
        }
    }
    g
}

/// Strongly connected components by Tarjan's algorithm on an explicit stack.
fn tarjan(adj: &[Vec<usize>]) -> Vec<Vec<usize>> {
    const UNSEEN: usize = usize::MAX;
    let n = adj.len();
    let mut index = vec![UNSEEN; n];
    let mut low = vec![0; n];
    let mut on_stack = vec![false; n];
    let mut stack = Vec::new();
    let mut sccs = Vec::new();
    let mut next = 0;
    let mut call: Vec<(usize, usize)> = Vec::new();
    for root in 0..n {
        if index[root] != UNSEEN {
            continue;
        }
        index[root] = next;
        low[root] = next;
        next += 1;
        stack.push(root);
        on_stack[root] = true;
        call.push((root, 0));
        while let Some(&(v, i)) = call.last() {
            if let Some(&w) = adj[v].get(i) {
                if let Some(top) = call.last_mut() {
                    top.1 += 1;
                }
                if index[w] == UNSEEN {
                    index[w] = next;
                    low[w] = next;
                    next += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    call.push((w, 0));
                } else if on_stack[w] {
                    low[v] = low[v].min(index[w]);
                }
                continue;
            }
            call.pop();
            if let Some(&(u, _)) = call.last() {
                low[u] = low[u].min(low[v]);
            }
            if low[v] == index[v] {
                let mut scc = Vec::new();
                while let Some(w) = stack.pop() {
                    on_stack[w] = false;
                    scc.push(w);
                    if w == v {
                        break;
                    }
                }
                scc.sort_unstable();
                sccs.push(scc);
            }
        }
    }
    sccs
}

/// Every import, definition, lineage and ordering cycle, one `P0330` per strongly connected component.
pub fn check_cycles(program: &ResolvedProgram) -> Vec<Diagnostic> {
    let edges = structural_edges(program);
    let mut nodes: BTreeSet<Node> = BTreeSet::new();
    for (from, outs) in &edges.out {
        nodes.insert(from.clone());
        nodes.extend(outs.iter().map(|(t, _)| t.clone()));
    }
    let nodes: Vec<Node> = nodes.into_iter().collect();
    let id: BTreeMap<&Node, usize> = nodes.iter().enumerate().map(|(i, n)| (n, i)).collect();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); nodes.len()];
    let mut spans: BTreeMap<(usize, usize), Span> = BTreeMap::new();
    for (from, outs) in &edges.out {
        let a = id[from];
        for (to, span) in outs {
            let b = id[to];
            adj[a].push(b);
            spans.entry((a, b)).or_insert(*span);
        }
    }
    for list in &mut adj {
        list.sort_unstable();
        list.dedup();
    }
    let mut sccs: Vec<Vec<usize>> = tarjan(&adj)
        .into_iter()
        .filter(|scc| scc.len() > 1 || adj[scc[0]].contains(&scc[0]))
        .collect();
    sccs.sort();
    sccs.into_iter()
        .map(|scc| cycle_diagnostic(&nodes, &adj, &spans, &scc))
        .collect()
}

fn cycle_diagnostic(
    nodes: &[Node],
    adj: &[Vec<usize>],
    spans: &BTreeMap<(usize, usize), Span>,
    scc: &[usize],
) -> Diagnostic {
    let members: BTreeSet<usize> = scc.iter().copied().collect();
    let start = scc[0];
    let mut parent: BTreeMap<usize, usize> = BTreeMap::new();
    let mut queue = VecDeque::from([start]);
    let mut last = start;
    'search: while let Some(v) = queue.pop_front() {
        for &w in &adj[v] {
            if !members.contains(&w) {
                continue;
            }
            if w == start {
                last = v;
                break 'search;
            }
            if let std::collections::btree_map::Entry::Vacant(slot) = parent.entry(w) {
                slot.insert(v);
                queue.push_back(w);
            }
        }
    }
    let mut path = vec![start];
    let mut at = last;
    while at != start {
        path.push(at);
        at = parent[&at];
    }
    path[1..].reverse();
    path.push(start);
    let hops: Vec<(usize, usize)> = path.windows(2).map(|w| (w[0], w[1])).collect();
    let text = path
        .iter()
        .map(|&i| nodes[i].describe())
        .collect::<Vec<_>>()
        .join(" -> ");
    let message = format!("dependency cycle: {text}");
    let mut diag = Diagnostic::syntax_error(
        Code::DependencyCycle,
        spans[&hops[0]],
        message,
        Code::DependencyCycle.explanation(),
    );
    for hop in &hops[1..] {
        diag.secondary.push(Label {
            span: spans[hop],
            text: format!(
                "{} depends on {}",
                nodes[hop.0].describe(),
                nodes[hop.1].describe()
            ),
        });
    }
    diag
}

// ---------------------------------------------------------------------------
// Obligation lineage
// ---------------------------------------------------------------------------

/// Claims and comparisons an obligation consumes through the `value` and `derived from` lineage of
/// the observables it reads.
pub fn derived_upstreams(p: &ResolvedProgram, obligation: &str) -> BTreeSet<String> {
    let mut start: Vec<String> = Vec::new();
    let collect = |e: &Expr, locals: &[&str], start: &mut Vec<String>| {
        let mut locals = locals.to_vec();
        free_names(e, &mut locals, &mut |path, _| {
            if p.observables.contains_key(&path.dotted()) {
                start.push(path.dotted());
            }
        });
    };
    if let Some(cmp) = p.compares.get(obligation) {
        start.extend(cmp.observed.iter().map(Path::dotted));
        collect(&cmp.model, &[], &mut start);
    } else if let Some(claim) = p.claims.get(obligation) {
        match &claim.goal {
            Goal::Relation {
                subject, condition, ..
            } => {
                collect(subject, &[], &mut start);
                collect(condition, &[], &mut start);
            }
            Goal::Prop(prop) => {
                let mut exprs = Vec::new();
                prop_exprs(prop, &mut Vec::new(), &mut |e, locals| {
                    exprs.push((e, locals.to_vec()));
                });
                for (e, locals) in exprs {
                    collect(e, &locals, &mut start);
                }
            }
        }
    }
    let mut seen = BTreeSet::new();
    let mut out = BTreeSet::new();
    while let Some(name) = start.pop() {
        if !seen.insert(name.clone()) {
            continue;
        }
        let Some(obs) = p.observables.get(&name) else {
            continue;
        };
        for stage in &obs.stages {
            match &stage.node {
                Stage::Value(e) => collect(e, &[], &mut start),
                Stage::DerivedFrom(paths) => {
                    for path in paths {
                        let d = path.dotted();
                        if p.observables.contains_key(&d) {
                            start.push(d);
                        } else if (p.claims.contains_key(&d) || p.compares.contains_key(&d))
                            && d != obligation
                        {
                            out.insert(d);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Primitive data leaves
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum DataLeaf {
    TableColumn {
        artifact_sha256: String,
        column: String,
    },
    TableWhole {
        artifact_sha256: String,
    },
    LiteralOrigin {
        module: String,
        name: String,
    },
}

impl DataLeaf {
    fn overlaps(&self, other: &Self) -> bool {
        match (self, other) {
            (
                DataLeaf::TableWhole { artifact_sha256: a },
                DataLeaf::TableColumn {
                    artifact_sha256: b, ..
                },
            )
            | (
                DataLeaf::TableColumn {
                    artifact_sha256: b, ..
                },
                DataLeaf::TableWhole { artifact_sha256: a },
            ) => a == b,
            _ => self == other,
        }
    }
}

struct Leaves<'p> {
    prog: &'p ElaboratedProgram,
    p: &'p ResolvedProgram,
    memo: BTreeMap<String, bool>,
    out: BTreeMap<DataLeaf, String>,
}

impl<'p> Leaves<'p> {
    fn new(prog: &'p ElaboratedProgram) -> Self {
        Self {
            prog,
            p: &prog.resolved,
            memo: BTreeMap::new(),
            out: BTreeMap::new(),
        }
    }

    fn leaf(&mut self, leaf: DataLeaf, label: String) {
        self.out.entry(leaf).or_insert(label);
    }

    fn literal(&mut self, name: &str) {
        let (module, orig) = self
            .p
            .symbol_origins
            .get(name)
            .cloned()
            .unwrap_or_else(|| ("<entry>".to_string(), name.to_string()));
        self.leaf(
            DataLeaf::LiteralOrigin { module, name: orig },
            format!("the literal value of `{name}`"),
        );
    }

    /// Visits the item behind `key` once; returns whether it reaches any data.
    fn once(&mut self, key: String, visit: impl FnOnce(&mut Self) -> bool) -> bool {
        if let Some(&reached) = self.memo.get(&key) {
            return reached;
        }
        self.memo.insert(key.clone(), false);
        let reached = visit(self);
        self.memo.insert(key, reached);
        reached
    }

    fn observable(&mut self, name: &str) -> bool {
        let p = self.p;
        let Some(obs) = p.observables.get(name) else {
            return false;
        };
        self.once(format!("obs:{name}"), |this| {
            let mut measured = false;
            for stage in &obs.stages {
                match &stage.node {
                    Stage::Value(e) => measured |= this.expr(e, Lexical::default(), &[]),
                    Stage::DerivedFrom(paths) => {
                        for path in paths {
                            if let Some(target) = resolve_global(p, &path.dotted()) {
                                this.target(target, None);
                            }
                        }
                    }
                    _ => {}
                }
            }
            if !measured {
                this.literal(name);
            }
            true
        })
    }

    fn expr(&mut self, e: &'p Expr, lex: Lexical<'p>, locals: &[&'p str]) -> bool {
        let mut locals = locals.to_vec();
        let mut found = Vec::new();
        free_names(e, &mut locals, &mut |path, column| {
            found.push((path, column));
        });
        let mut reached = false;
        for (path, column) in found {
            if let Some(target) = resolve(self.p, lex, path) {
                reached |= self.target(target, column);
            }
        }
        reached
    }

    fn target(&mut self, target: Target<'p>, column: Option<&str>) -> bool {
        let p = self.p;
        match target {
            Target::Node(Node::Observable(o)) => self.observable(&o),
            Target::Node(Node::Def(d)) => {
                let def = &p.defs[&d].def;
                self.once(format!("def:{d}"), |this| {
                    let params: Vec<&str> =
                        def.params.iter().map(|x| x.name.text.as_str()).collect();
                    this.expr(&def.body, Lexical::default(), &params)
                })
            }
            Target::Node(Node::Convention(c)) => {
                let value = &p.conventions[&c].value;
                self.once(format!("convention:{c}"), |this| {
                    this.expr(value, Lexical::default(), &[])
                })
            }
            Target::Node(Node::TheoryDef(t, d)) => {
                let theory = &p.theories[&t];
                self.theory_def(theory, &d)
            }
            Target::Node(Node::BridgeArm(b, a)) => {
                let bridge = &p.bridges[&b];
                self.bridge_arm(bridge, &a)
            }
            Target::Node(Node::Module(_)) => false,
            Target::Node(Node::Obligation(o)) => self.obligation(&o),
            Target::Artifact(name) => {
                let Some(art) = p.artifacts.get(name) else {
                    return false;
                };
                if art.kind != ArtifactKind::Table {
                    return false;
                }
                let sha = match self.prog.artifacts.get(name) {
                    Some(LoadedArtifact::Table(_, sha)) => sha.clone(),
                    _ => format!("unloaded:{name}"),
                };
                match column {
                    Some(col) => self.leaf(
                        DataLeaf::TableColumn {
                            artifact_sha256: sha,
                            column: col.to_string(),
                        },
                        format!("`{name}[\"{col}\"]`"),
                    ),
                    None => self.leaf(
                        DataLeaf::TableWhole {
                            artifact_sha256: sha,
                        },
                        format!("the table `{name}`"),
                    ),
                }
                true
            }
            Target::InlineTable(name) => {
                self.literal(name);
                true
            }
            Target::Theory(t) => self.theory(t),
            Target::Bridge(b) => self.bridge(b),
            Target::Condition(c) => {
                let cond = &p.conditions[c];
                self.once(format!("condition:{c}"), |this| {
                    let params: Vec<&str> =
                        cond.params.iter().map(|x| x.name.text.as_str()).collect();
                    let mut exprs = Vec::new();
                    prop_exprs(&cond.body, &mut params.clone(), &mut |e, locals| {
                        exprs.push((e, locals.to_vec()));
                    });
                    let mut reached = false;
                    for (e, locals) in exprs {
                        reached |= this.expr(e, Lexical::default(), &locals);
                    }
                    reached
                })
            }
            Target::Shared(_) => false,
        }
    }

    fn theory_def(&mut self, theory: &'p ResolvedTheory, d: &str) -> bool {
        let Some(def) = theory.defs.get(d) else {
            return false;
        };
        self.once(format!("theory:{}.{d}", theory.name), |this| {
            let params: Vec<&str> = def.params.iter().map(|x| x.name.text.as_str()).collect();
            let lex = Lexical {
                theory: Some(theory),
                bridge: None,
            };
            this.expr(&def.body, lex, &params)
        })
    }

    fn theory(&mut self, theory: &'p ResolvedTheory) -> bool {
        let mut reached = false;
        for d in theory.defs.keys() {
            reached |= self.theory_def(theory, d);
        }
        reached
    }

    fn bridge_arm(&mut self, bridge: &'p ResolvedBridge, a: &str) -> bool {
        let Some(arm) = bridge.arms.iter().find(|arm| arm.label.text == a) else {
            return false;
        };
        let theory = self.p.theories.get(&bridge.theory);
        self.once(format!("bridge:{}.{a}", bridge.name), |this| {
            let binders: Vec<&str> = arm.binders.iter().map(|x| x.text.as_str()).collect();
            let lex = Lexical {
                theory,
                bridge: Some(bridge),
            };
            this.expr(&arm.body, lex, &binders)
        })
    }

    fn bridge(&mut self, bridge: &'p ResolvedBridge) -> bool {
        let mut reached = false;
        for arm in &bridge.arms {
            reached |= self.bridge_arm(bridge, &arm.label.text);
        }
        reached
    }

    fn judges(&mut self, judges: &'p [crate::syntax::span::Spanned<Judge>]) -> bool {
        let mut reached = false;
        for judge in judges {
            if let Judge::At(bindings) = &judge.node {
                for e in bindings.iter().flat_map(|b| b.value.exprs()) {
                    reached |= self.expr(e, Lexical::default(), &[]);
                }
            }
        }
        reached
    }

    fn obligation(&mut self, name: &str) -> bool {
        let p = self.p;
        self.once(format!("obligation:{name}"), |this| {
            let mut reached = false;
            if let Some(cmp) = p.compares.get(name) {
                for path in &cmp.observed {
                    reached |= this.observable(&path.dotted());
                }
                reached |= this.model(cmp);
            } else if let Some(claim) = p.claims.get(name) {
                match &claim.goal {
                    Goal::Relation {
                        subject, condition, ..
                    } => {
                        reached |= this.expr(subject, Lexical::default(), &[]);
                        reached |= this.expr(condition, Lexical::default(), &[]);
                    }
                    Goal::Prop(prop) => {
                        let mut exprs = Vec::new();
                        prop_exprs(prop, &mut Vec::new(), &mut |e, locals| {
                            exprs.push((e, locals.to_vec()));
                        });
                        for (e, locals) in exprs {
                            reached |= this.expr(e, Lexical::default(), &locals);
                        }
                    }
                }
                reached |= this.judges(&claim.judges);
            }
            reached
        })
    }

    /// The model side: the model expression, the bridges it maps through onto the observations, and
    /// every `at` binding.
    fn model(&mut self, cmp: &'p ResolvedCompare) -> bool {
        let p = self.p;
        let mut reached = self.expr(&cmp.model, Lexical::default(), &[]);
        let mut theories = Vec::new();
        free_names(&cmp.model, &mut Vec::new(), &mut |path, _| {
            if let Some(t) = p.theories.get(&path.dotted()) {
                theories.push(t);
            }
        });
        for t in theories {
            for b in p.bridges.values().filter(|b| {
                b.theory == t.name && cmp.observed.iter().any(|o| o.dotted() == b.target)
            }) {
                reached |= self.bridge(b);
            }
        }
        reached | self.judges(&cmp.judges)
    }
}

fn first_overlap<'a>(
    a: &'a BTreeMap<DataLeaf, String>,
    b: &'a BTreeMap<DataLeaf, String>,
) -> Option<(&'a String, &'a String)> {
    a.iter().find_map(|(la, na)| {
        b.iter()
            .find(|(lb, _)| la.overlaps(lb))
            .map(|(_, nb)| (na, nb))
    })
}

fn observed_leaves(program: &ElaboratedProgram, obs: &str) -> BTreeMap<DataLeaf, String> {
    let mut leaves = Leaves::new(program);
    leaves.observable(obs);
    leaves.out
}

/// Two observations of one joint comparison that read the same primitive data would count it twice.
pub fn detect_aliased_data_leaves<'p>(
    program: &'p ElaboratedProgram,
    compare: &'p ResolvedCompare,
) -> Option<String> {
    if compare.observed.len() < 2 {
        return None;
    }
    let names: Vec<String> = compare.observed.iter().map(Path::dotted).collect();
    let sets: Vec<BTreeMap<DataLeaf, String>> =
        names.iter().map(|n| observed_leaves(program, n)).collect();
    for (i, a) in sets.iter().enumerate() {
        for (j, b) in sets.iter().enumerate().skip(i + 1) {
            if let Some((what, _)) = first_overlap(a, b) {
                return Some(format!(
                    "`{}` and `{}` both read {what}, so the joint comparison would count it twice",
                    names[i], names[j]
                ));
            }
        }
    }
    None
}

/// A model calibrated on the very data it is compared with cannot test that data.
pub fn detect_circular_calibration<'p>(
    program: &'p ElaboratedProgram,
    compare: &'p ResolvedCompare,
) -> Option<String> {
    let mut observed = Leaves::new(program);
    for path in &compare.observed {
        observed.observable(&path.dotted());
    }
    let mut model = Leaves::new(program);
    model.model(compare);
    first_overlap(&model.out, &observed.out).map(|(what, _)| {
        format!(
            "the model side of `{}` reads {what}, which the observed side also measures",
            compare.name
        )
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::parser::parse;
    use crate::syntax::resolve::{resolve_modules, resolve_program};
    use crate::syntax::span::{FileId, SourceFile};

    fn cycles(text: &str) -> (SourceFile, Vec<Diagnostic>) {
        let file = SourceFile::with_id(FileId(0), "cycle.plumb", text);
        let parsed = parse(&file);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let (program, diags) = resolve_modules(&[parsed.module]);
        assert!(diags.is_empty(), "{diags:?}");
        (file.clone(), check_cycles(&program))
    }

    fn one_cycle(text: &str, anchor: &str, members: &[&str]) {
        let (file, diags) = cycles(text);
        let [diag] = diags.as_slice() else {
            panic!("expected one cycle: {diags:?}");
        };
        assert_eq!(diag.code, Code::DependencyCycle);
        assert_eq!(diag.code.as_str(), "P0330");
        assert_eq!(file.slice(diag.primary.span), anchor, "{}", diag.message);
        for m in members {
            assert!(diag.message.contains(m), "{} lacks {m}", diag.message);
        }
    }

    #[test]
    fn acyclic_examples_have_no_cycles() {
        for text in [
            include_str!("../../examples/cosmology/desi_bao.plumb"),
            include_str!("../../examples/cosmology/rotation_curve.plumb"),
            include_str!("../../examples/cosmology/sn_photometry.plumb"),
            include_str!("../../examples/particle/muon_g2.plumb"),
        ] {
            assert!(cycles(text).1.is_empty());
        }
    }

    #[test]
    fn def_recursion_is_a_cycle() {
        one_cycle("def f := 1 + f\n", "f", &["def `f` -> def `f`"]);
        one_cycle(
            "def ping (x : Dimensionless) := pong(x)\ndef pong (x : Dimensionless) := 2 * ping(x)\n",
            "pong",
            &["def `ping` -> def `pong` -> def `ping`"],
        );
    }

    #[test]
    fn shadowing_parameters_are_not_references() {
        assert!(
            cycles("def f (f : Dimensionless) := f + 1\ndef g := sum(g in range(0, 3), g)\n")
                .1
                .is_empty()
        );
    }

    #[test]
    fn theory_and_bridge_arm_recursion_are_cycles() {
        one_cycle(
            "theory t\n  param a : Dimensionless\n  def p := q + a\n  def q := t.p\n",
            "q",
            &["def `t.p`", "def `t.q`"],
        );
    }

    #[test]
    fn value_and_lineage_cycles_are_reported() {
        let base = "assumption stat.g : StatisticalModel\n";
        one_cycle(
            &format!(
                "{base}measurement a : Scalar[demo.a, Dimensionless]\n  value b + 1\n  noise gaussian(sigma := 1) assuming stat.g\nmeasurement b : Scalar[demo.a, Dimensionless]\n  value a - 1\n  noise gaussian(sigma := 1) assuming stat.g\n"
            ),
            "b",
            &["observable `a`", "observable `b`"],
        );
        one_cycle(
            &format!(
                "{base}prediction a : Scalar[demo.a, Dimensionless]\n  value 1\n  derived from b\nprediction b : Scalar[demo.a, Dimensionless]\n  value 2\n  derived from a\n"
            ),
            "b",
            &["observable `a` -> observable `b` -> observable `a`"],
        );
    }

    #[test]
    fn scope_after_cycles_are_reported() {
        let src = "assumption stat.g : StatisticalModel\nmeasurement a : Scalar[demo.a, Dimensionless]\n  value 1\n  noise gaussian(sigma := 1) assuming stat.g\ntheory t\n  param m : Dimensionless\nbridge tb : t -> a\n  | a => m\ncompare c1 : a ~ tb\n  at m := 1\n  := by gaussian_ldlt\ncompare c2 : a ~ tb\n  at m := 1\n  := by gaussian_ldlt\nscope s\n  obligation c1 after c2\n  obligation c2 after c1\n";
        one_cycle(
            src,
            "c2",
            &["obligation `c1` -> obligation `c2` -> obligation `c1`"],
        );
        let selfloop = src.replace("after c2\n  obligation c2 after c1", "after c1");
        one_cycle(&selfloop, "c1", &["obligation `c1` -> obligation `c1`"]);
    }

    fn import_cycles(modules: &[(&str, &str)]) -> Vec<Diagnostic> {
        let entry = SourceFile::with_id(FileId(0), "main.plumb", "import m.a\n");
        let library: BTreeMap<String, crate::syntax::ast::Module> = modules
            .iter()
            .enumerate()
            .map(|(i, (name, text))| {
                let file = SourceFile::with_id(FileId(1 + i as u32), *name, *text);
                (name.to_string(), parse(&file).module)
            })
            .collect();
        let (program, diags) = resolve_program(&[parse(&entry).module], &library, &BTreeSet::new());
        assert!(diags.is_empty(), "{diags:?}");
        check_cycles(&program)
    }

    #[test]
    fn import_cycles_of_two_and_three_modules() {
        let two = import_cycles(&[("m.a", "import m.b\n"), ("m.b", "import m.a\n")]);
        let [diag] = two.as_slice() else {
            panic!("{two:?}");
        };
        assert_eq!(diag.code, Code::DependencyCycle);
        assert!(
            diag.message
                .contains("module `m.a` -> module `m.b` -> module `m.a`")
        );
        let three = import_cycles(&[
            ("m.a", "import m.b\n"),
            ("m.b", "import m.c\n"),
            ("m.c", "import m.a\n"),
        ]);
        let [diag] = three.as_slice() else {
            panic!("{three:?}");
        };
        assert!(
            diag.message
                .contains("module `m.a` -> module `m.b` -> module `m.c` -> module `m.a`"),
            "{}",
            diag.message
        );
        assert!(import_cycles(&[("m.a", "import m.b\n"), ("m.b", "")]).is_empty());
    }

    #[test]
    fn deep_chains_do_not_exhaust_the_stack() {
        let mut src = String::from("def d0 := d4999\n");
        for k in 1..5000 {
            src.push_str(&format!("def d{k} := d{}\n", k - 1));
        }
        let file = SourceFile::with_id(FileId(0), "deep.plumb", src);
        let (program, _) = resolve_modules(&[parse(&file).module]);
        let diags = std::thread::Builder::new()
            .stack_size(256 << 10)
            .spawn(move || check_cycles(&program))
            .unwrap()
            .join()
            .unwrap();
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].secondary.len(), 4999);
    }

    #[test]
    fn tarjan_finds_components_iteratively() {
        let adj = vec![vec![1], vec![2], vec![0, 3], vec![3], vec![]];
        let mut sccs = tarjan(&adj);
        sccs.sort();
        assert_eq!(sccs, vec![vec![0, 1, 2], vec![3], vec![4]]);
    }

    #[test]
    fn leaf_overlap_covers_whole_tables() {
        let col = DataLeaf::TableColumn {
            artifact_sha256: "s".into(),
            column: "v".into(),
        };
        let whole = DataLeaf::TableWhole {
            artifact_sha256: "s".into(),
        };
        let other = DataLeaf::TableColumn {
            artifact_sha256: "s".into(),
            column: "w".into(),
        };
        assert!(col.overlaps(&whole) && whole.overlaps(&other) && !col.overlaps(&other));
    }
}
